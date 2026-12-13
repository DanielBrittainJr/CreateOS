//! Independent Host-Side QEMU QMP + TCG `-d int` Security Oracle (Daybreak #3 Finding #2).
//!
//! Replaces guest-serial trust with host-observed hardware/emulator ground truth:
//!   1. Launches QEMU with `-no-shutdown -d int -D <int.log> -qmp tcp:127.0.0.1:<port>,server=on,wait=off`.
//!   2. Waits for QEMU's genuine QMP `SHUTDOWN` (`guest-shutdown`) event so the VM freezes
//!      in-place at the exact post-seal or post-fault architectural state.
//!   3. Queries QEMU directly via QMP `human-monitor-command` (outside guest control):
//!      - `info registers`  -> CR0 (PG/PE/WP), CR2, CR3, CR4 (SMEP/SMAP/UMIP/OSXSAVE/!PGE/!PCIDE/!LA57),
//!                             EFER (LME/LMA/NXE/!SCE), GDT (base, limit), IDT (base, limit).
//!      - `xp /1wx 0xfed9001c` -> Intel VT-d GSTS (TES/RTPS/QIES/IRES/IRTPS).
//!      - `xp /1gx 0xfed90020` + `xp /512gx <root_pa>` -> VT-d Legacy RTADDR & all-zero Deny-All root table.
//!      - `xp /1gx 0xfed900b8` + `xp /512gx <irt_pa>`  -> VT-d IRTA (256-entry) & all-zero empty IRT.
//!      - `gva2gpa 0xfed90000` / `gva2gpa 0xe0000000` / `gva2gpa <CR2>` -> MMU unmapped verification.
//!   4. Parses QEMU TCG's host-written `-d int` trace for genuine hardware traps (`vec`, `err`, `cpl`, `CR2`).
//!
//! A fake or modified guest printing spoofed serial strings CANNOT forge QMP register/VT-d/MMU state
//! or QEMU TCG's host-emitted exception trace.

use std::fs;
use std::io::{BufRead, BufReader, Write};
use std::net::{TcpListener, TcpStream};
use std::path::Path;
use std::process::{Command, Stdio};
use std::thread;
use std::time::{Duration, Instant};

use crate::json_lock::ToolLock;

#[derive(Debug, Clone)]
pub struct TcgException {
    pub vec: u8,
    pub err: u32,
    pub cpl: u8,
    pub cr2: Option<u64>,
    pub cs: u16,
    pub ip: u64,
    pub rcx: u64,
    pub rdx: u64,
    pub rsp: u64,
    pub cr3: u64,
}

#[derive(Debug, Clone)]
pub struct HostQemuObservation {
    pub shutdown_event_ok: bool,
    pub clean_exit: bool,
    pub cr0: u64,
    pub cr2: u64,
    pub cr3: u64,
    pub cr4: u64,
    pub efer: u64,
    pub gdt_base: u64,
    pub gdt_limit: u32,
    pub idt_base: u64,
    pub idt_limit: u32,
    pub vtd_gsts: u32,
    pub vtd_rtaddr: u64,
    pub vtd_root_all_zero: bool,
    pub vtd_irta: u64,
    pub vtd_irt_all_zero: bool,
    pub dmar_unmapped: bool,
    pub ecam_unmapped: bool,
    pub cr2_unmapped: bool,
    pub exceptions: Vec<TcgException>,
    v1: Option<Result<V1Tables, String>>,
    /// Secondary diagnostics only (never authoritative without host oracle verification).
    pub serial_diag: String,
}

impl HostQemuObservation {
    pub fn count_ring3_vec(&self, vec: u8) -> usize {
        self.exceptions
            .iter()
            .filter(|e| e.cpl == 3 && e.vec == vec)
            .count()
    }

    pub fn count_ring3_external_irq(&self) -> usize {
        self.exceptions
            .iter()
            .filter(|e| e.cpl == 3 && e.vec >= 32)
            .count()
    }

    pub fn ring0_pf_matching(&self, expected_err: u32, exact_cr2: Option<u64>, cr2_low12: Option<u64>) -> Option<u64> {
        for e in &self.exceptions {
            if e.cpl == 0 && e.vec == 14 && e.err == expected_err {
                if let Some(c) = e.cr2 {
                    if let Some(want) = exact_cr2 {
                        if c != want {
                            continue;
                        }
                    }
                    if let Some(lo) = cr2_low12 {
                        if (c & 0xFFF) != lo {
                            continue;
                        }
                    }
                    return Some(c);
                }
            }
        }
        None
    }

    /// Authoritative host-side oracle check for Normal Boot security controls.
    pub fn verify_normal_boot_host_oracle(&self) -> Result<(), String> {
        if !self.shutdown_event_ok || !self.clean_exit {
            return Err(format!(
                "HOST ORACLE: missing genuine QMP guest-shutdown or non-zero exit (shutdown={}, clean_exit={})",
                self.shutdown_event_ok, self.clean_exit
            ));
        }
        // CR0: PG(31), WP(16), NE(5), PE(0)
        let cr0_req = (1u64 << 31) | (1u64 << 16) | (1u64 << 5) | 1u64;
        if (self.cr0 & cr0_req) != cr0_req {
            return Err(format!("HOST ORACLE: CR0=0x{:x} missing PG/WP/NE/PE", self.cr0));
        }
        // CR4: SMAP(21), SMEP(20), OSXSAVE(18), UMIP(11), PAE(5); FORBIDDEN: PCIDE(17), LA57(12), PGE(7)
        let cr4_req = (1u64 << 21) | (1u64 << 20) | (1u64 << 18) | (1u64 << 11) | (1u64 << 5);
        let cr4_forbid = (1u64 << 17) | (1u64 << 12) | (1u64 << 7);
        if (self.cr4 & cr4_req) != cr4_req || (self.cr4 & cr4_forbid) != 0 {
            return Err(format!(
                "HOST ORACLE: CR4=0x{:x} failed SMEP/SMAP/UMIP/OSXSAVE/!PGE/!PCIDE/!LA57 check",
                self.cr4
            ));
        }
        // EFER: NXE(11), LMA(10), LME(8); FORBIDDEN: SCE(0)
        let efer_req = (1u64 << 11) | (1u64 << 10) | (1u64 << 8);
        if (self.efer & efer_req) != efer_req || (self.efer & 1u64) != 0 {
            return Err(format!("HOST ORACLE: EFER=0x{:x} failed NXE/LMA/LME/!SCE check", self.efer));
        }
        // Sealed GDT limit == 0x37 (55 bytes = 7 descriptors) & 256-vector IDT limit == 0x0fff
        if self.gdt_limit != 0x37 || self.gdt_base == 0 {
            return Err(format!(
                "HOST ORACLE: GDT base=0x{:x} limit=0x{:x} != 0x37",
                self.gdt_base, self.gdt_limit
            ));
        }
        if self.idt_limit != 0x0fff || self.idt_base == 0 {
            return Err(format!(
                "HOST ORACLE: IDT base=0x{:x} limit=0x{:x} != 0xfff",
                self.idt_base, self.idt_limit
            ));
        }
        // Intel VT-d GSTS: TES(31), RTPS(30), QIES(26), IRES(25), IRTPS(24); CFI(23) MUST be 0
        let vtd_req = 0xC700_0000u32;
        if (self.vtd_gsts & vtd_req) != vtd_req || (self.vtd_gsts & (1u32 << 23)) != 0 {
            return Err(format!(
                "HOST ORACLE: VT-d GSTS=0x{:08x} failed TES/RTPS/QIES/IRES/IRTPS/!CFI check",
                self.vtd_gsts
            ));
        }
        if self.vtd_rtaddr == 0 || (self.vtd_rtaddr & 0xFFF) != 0 || !self.vtd_root_all_zero {
            return Err(format!(
                "HOST ORACLE: VT-d RTADDR=0x{:x} root_all_zero={} failed deny-all root check",
                self.vtd_rtaddr, self.vtd_root_all_zero
            ));
        }
        if (self.vtd_irta & 0xF) != 7 || !self.vtd_irt_all_zero {
            return Err(format!(
                "HOST ORACLE: VT-d IRTA=0x{:x} irt_all_zero={} failed empty 256-entry IRT check",
                self.vtd_irta, self.vtd_irt_all_zero
            ));
        }
        if !self.dmar_unmapped {
            return Err("HOST ORACLE: DMAR MMIO 0xfed90000 is STILL MAPPED in active CR3!".into());
        }
        if !self.ecam_unmapped {
            return Err("HOST ORACLE: PCIe ECAM 0xe0000000 is STILL MAPPED in active CR3!".into());
        }
        // Host-observed TCG `-d int` proves genuine Ring-3 execution, hostile traps, torn-col #PF,
        // live quarantine strikes, and timer preemption occurred on the virtual CPU!
        // DOM_V1 must never make a missing legacy probe pass.
        let v = self.v1.as_ref().ok_or("missing V1 QMP walk")?.as_ref().map_err(Clone::clone)?;
        let legacy = self.exceptions.iter().filter(|e| e.cpl == 3 && e.cr3 != v.root && e.cr3 != v.v1l);
        let r3_ud = legacy.clone().filter(|e| e.vec == 6).count();
        let r3_pf = legacy.clone().filter(|e| e.vec == 14).count();
        let r3_gp = legacy.clone().filter(|e| e.vec == 13).count();
        let r3_irq = legacy.clone().filter(|e| e.vec >= 32).count();
        if r3_ud < 20 {
            return Err(format!("HOST ORACLE: TCG observed only {r3_ud} Ring-3 #UD exits (expected >=20)"));
        }
        if r3_pf < 10 {
            return Err(format!("HOST ORACLE: TCG observed only {r3_pf} Ring-3 #PF traps (expected >=10)"));
        }
        if r3_gp < 5 {
            return Err(format!("HOST ORACLE: TCG observed only {r3_gp} Ring-3 #GP traps (expected >=5)"));
        }
        if r3_irq < 1 {
            return Err("HOST ORACLE: TCG observed 0 Ring-3 external timer preempts".into());
        }
        if !legacy.clone().any(|e| e.vec == 14 && e.cr2 == Some(0x0000_0100_0000_6000)) {
            return Err("HOST ORACLE: TCG did not observe genuine Ring-3 torn-column #PF at 0x10000006000".into());
        }
        if !legacy.clone().any(|e| e.vec == 14 && e.cr2 == Some(0)) {
            return Err("HOST ORACLE: TCG did not observe genuine Ring-3 quarantine null-write #PF at CR2=0".into());
        }
        Ok(())
    }
}

const BASE: u64 = 0x100_0000_0000;
const CTX: u64 = BASE + 0x4000;
const RSP: u64 = BASE + 0x2ff8;
const PA: u64 = 0x0000_007f_ffff_f000;
const XD: u64 = 1 << 63;

#[derive(Debug, Clone)]
struct V1Tables {
    active: bool,
    root: u64,
    v1l: u64,
    v1l_pages: u64,
    v1l_active: bool,
    dom1: u64,
    dom2: u64,
}

// QMP reports GDTR and IDTR, not the address of the kernel's XSAVE
// buffer. Relocate this exact variant's /map against GDTR, cross-check
// IDTR and independently check the expected roots in TCG dumps.
fn inspect_v1_tables(obs: &HostQemuObservation, map: &Path, active: bool, v1l_active: bool,
    writer: &mut TcpStream, reader: &mut BufReader<TcpStream>) -> Result<V1Tables, String> {
    let text = fs::read_to_string(map).map_err(|e| e.to_string())?;
    let symbol = |name: &str| -> Result<u64, String> {
        let mut matches = text.lines().filter_map(|line| {
            let mut fields = line.split_whitespace();
            fields.next()?;
            let sym = fields.next()?.split('.').next()?;
            if sym != name && !(sym.starts_with("_R") && sym.ends_with(name)) { return None; }
            u64::from_str_radix(fields.next()?, 16).ok()
        });
        match (matches.next(), matches.next()) {
            (Some(va), None) => Ok(va),
            _ => Err(format!("missing/ambiguous kernel map symbol {name}")),
        }
    };
    let gdt = symbol("KPTI_GDT_PAGE")?;
    let relocate = |name| -> Result<u64, String> {
        let va = symbol(name)?.wrapping_sub(gdt).wrapping_add(obs.gdt_base);
        if va & !PA != 0 || va < 0x10_0000 { return Err(format!("invalid {name} PA {va:#x}")); }
        Ok(va)
    };
    let v = V1Tables { active, root: relocate("5V1_PT")?, dom1: relocate("7DOM1_PT")?, dom2: relocate("7DOM2_PT")?,
        v1l: relocate("6V1L_PT")?, v1l_pages: relocate("9V1L_PAGES")?, v1l_active };
    let xsave = relocate("KPTI_CLEAN_XSAVE_PAGE")?;
    let pages = relocate("6paging2V1")?;
    if relocate("KPTI_IDT_PAGE")? != obs.idt_base { return Err("IDT relocation mismatch".into()); }
    let mut xp = |addr: u64, n: usize| -> Result<Vec<u64>, String> {
        let entries = parse_xp_values(&qmp_hmp(writer, reader, &format!("xp /{n}gx 0x{addr:x}"))?);
        if entries.len() != n { return Err(format!("short xp at {addr:#x}")); }
        Ok(entries)
    };
    let mut used = std::collections::BTreeSet::new();
    for addr in [obs.gdt_base, obs.idt_base, xsave, obs.cr3, v.dom1, v.dom2, v.root, v.v1l] {
        if addr & !PA != 0 || !used.insert(addr) { return Err("aliased root or privileged page".into()); }
    }
    if xp(xsave+0xff8, 1)?[0] != 1 { return Err("XSAVE seal latch missing".into()); }
    inspect_v1l_tables(&v, pages, &mut used, &mut xp)?;
    let root = xp(v.root, 512)?;
    if root[0] & !(PA|0x20) != 3 || root[0] & PA == 0
        || root.iter().enumerate().any(|(i,&x)| i != 0 && !(i == 2 && active) && x != 0) {
        return Err(format!("V1 PML4 invalid (active={active}, PML4[2]={:#x})", root[2]));
    }
    // Both checkpoints are outside execution, after the previous revoke
    // and before staging any following chunk.
    if xp(pages, 512)?.iter().any(|&x| x != 0xcccc_cccc_cccc_cccc) {
        return Err("V1 residual code at shutdown".into());
    }
    if !active {
        if xp(v.root + 10*4096, 512)?.iter().any(|&x| x != 0) {
            return Err("V1 inactive user PT was not cleared".into());
        }
        return Ok(v);
    }
    let mut link = root[2];
    let mut pt = Vec::new();
    for level in 0..3 {
        let addr = link & PA;
        if link & !(PA|0x20) != 7 || addr != v.root + (8+level)*4096 || !used.insert(addr) {
            return Err(format!("V1 bad user link at {level}: {link:#x}"));
        }
        pt = xp(addr, 512)?;
        if level < 2 && pt[1..].iter().any(|&x| x != 0) { return Err("V1 stray user subtree".into()); }
        link = pt[0];
    }
    let mut leaves = 0;
    for (i, &pte) in pt.iter().enumerate() {
        let (rights, frame) = match i {
            0 => (5, 0),
            2 => (XD | 7, 1),
            4 => (XD | 5, 2),
            6 => (XD | 7, 11),
            8..=11 => (XD | 5, i-5),
            17..=26 => (XD | 7, i-5),
            _ if pte == 0 => continue,
            _ => return Err(format!("V1 nonzero guard/unused PT[{i}]")),
        };
        let addr = pte & PA;
        if pte & !(PA|0x60) != rights || addr != pages + frame as u64 * 4096 || !used.insert(addr)
            || (v.root..v.root+11*4096).contains(&addr) {
            return Err(format!("V1 permissions/PFN mismatch at PT[{i}]={pte:#x}"));
        }
        leaves += 1;
    }
    let input = [16384i64, 65536, -65536, 131072, -131072, 196608, -1, 49152];
    if leaves != 18 || xp(pt[8] & PA, 8)? != input.map(|x| x as u64) {
        return Err("V1 active leaf count or Orbit input mismatch".into());
    }
    let ctx = xp(pt[4] & PA, 17)?;
    for (i,&va) in ctx.iter().enumerate() {
        let want = match i {
            0..=3 => BASE + (8+i as u64)*4096,
            4..=13 => BASE + (17+i as u64-4)*4096,
            16 => BASE + 0x6000,
            _ => 0,
        };
        if va != want { return Err(format!("V1 ctx[{i}]={va:#x}")); }
    }
    Ok(v)
}

impl HostQemuObservation {
    pub fn verify_step9_v1(&self, expected_lens: &[u64; 6], active: bool) -> Result<(), String> {
        let v = self.v1.as_ref().ok_or("missing V1 QMP walk")?.as_ref().map_err(Clone::clone)?;
        if v.active != active || !self.clean_exit || !self.shutdown_event_ok { return Err("V1 shutdown mismatch".into()); }
        let [source, a, b, c, x, y] = *expected_lens;
        // Earlier DOM1 probes also use RCX=CTX and RSP=RSP. Identify the
        // third root by SourceBeat's row count AND exact UD2 instruction.
        let mut roots = std::collections::BTreeSet::new();
        for e in self.exceptions.iter().filter(|e| e.cpl == 3) {
            roots.insert(e.cr3);
            if e.vec == 6 && e.rcx == CTX && e.rsp == RSP && e.rdx == 4 && e.ip == BASE+source-2
                && e.cr3 != v.root { return Err("ambiguous SourceBeat CR3".into()); }
        }
        let mut expected = std::collections::BTreeSet::from([v.dom1, v.dom2, v.root]);
        if !active { expected.insert(v.v1l); }
        if roots != expected || (active && self.exceptions.iter().any(|e| e.cr3 == v.v1l)) {
            return Err(format!("V1 TCG vs QMP root mismatch: {roots:x?} vs {v:x?}"));
        }
        let events: Vec<_> = self.exceptions.iter().filter(|e| e.cr3 == v.root).collect();
        let ud = events.iter().filter(|e| e.vec == 6).count();
        if ud != if active { 9 } else { 22 } || events.len() != if active { 9 } else { 25 }
            || events.iter().any(|e| e.cpl != 3 || e.cs != 0x33 || !matches!(e.vec, 6|14|64) || e.rcx != CTX) {
            return Err(format!("V1 O6/O7: invalid count, privilege, context or unexpected trap: {events:x?}"));
        }
        let clean = |i: usize, len, rows| -> Result<(), String> {
            let e = events[i];
            if e.vec != 6 || e.err != 0 || e.ip != BASE+len-2 || e.rsp != RSP || e.rdx != rows {
                return Err(format!("V1 UD2 #{i} expected len={len} rows={rows}, got {e:x?}"));
            }
            Ok(())
        };
        for i in 0..3 { clean(i, source, 4)?; }
        for i in 0..6 { clean(i+3, [a,b,c][i%3], 8)?; }
        if !active {
            for i in 0..10 { clean(i+9, [x,y][i%2], 8)?; }
            for (idx, ip, addr) in [(19, BASE+10, BASE+0x8000), (20, BASE, CTX)] {
                let e = events[idx];
                if e.vec != 14 || e.err != 7 || e.ip != ip || e.cr2 != Some(addr) || e.rdx != 8 || e.rsp != RSP {
                    return Err(format!("V1 write fault #{idx} mismatch: {e:x?}"));
                }
            }
            clean(21, x, 8)?;
            let irq = events[22];
            if irq.vec != 64 || irq.err != 0 || irq.rdx != 8 || !(BASE..BASE+y).contains(&irq.ip) {
                return Err(format!("V1 O5 IRQ mismatch: {irq:x?}"));
            }
            clean(23, x, 8)?;
            clean(24, y, 8)?;
        }
        println!("  V1 host CR3={:#x} DOM1={:#x} DOM2={:#x} UD2={ud} active={active}", v.root, v.dom1, v.dom2);
        Ok(())
    }
}

// Walk the captured guest memory, independent of the guest's audit and serial output.
fn inspect_v1l_tables(
    v: &V1Tables, v1_pages: u64, used: &mut std::collections::BTreeSet<u64>,
    xp: &mut impl FnMut(u64, usize) -> Result<Vec<u64>, String>,
) -> Result<(), String> {
    let b = v.v1l_pages;
    let end = b + 228*4096;
    let pool = b + 4*4096;
    // Reserve the entire backing allocation even on the Step 9 freeze. Track
    // the individual active leaves separately so a duplicate cannot hide here.
    for i in 1..11 {
        if !used.insert(v.v1l + i*4096) { return Err("aliased V1L table".into()); }
    }
    for addr in (b..end).step_by(4096) {
        if !used.insert(addr) || (v1_pages..v1_pages + 24*4096).contains(&addr)
            || [v.root, v.dom1, v.dom2].iter().any(|&t| (t..t+11*4096).contains(&addr)) {
            return Err(format!("aliased V1L page {addr:#x}"));
        }
    }
    let root = xp(v.v1l, 512)?;
    if root[0] & !0x20 != ((v.v1l + 4096) | 3)
        || root.iter().enumerate().any(|(i,&e)| i != 0 && !(i == 2 && v.v1l_active) && e != 0) {
        return Err(format!("V1L PML4 invalid, link={:#x}", root[2]));
    }
    if xp(b, 512)?.iter().any(|&e| e != 0xcccc_cccc_cccc_cccc) {
        return Err("V1L code not scrubbed".into());
    }
    if !v.v1l_active {
        if xp(v.v1l + 10*4096, 512)?.iter().any(|&e| e != 0) {
            return Err("V1L inactive user PT not cleared".into());
        }
        return Ok(());
    }
    let mut link = root[2];
    let mut pt = Vec::new();
    for level in 8..=10 {
        let addr = v.v1l + level*4096;
        if link & !0x20 != (addr | 7) { return Err(format!("V1L bad link {level}: {link:#x}")); }
        pt = xp(addr, 512)?;
        if level < 10 && pt[1..].iter().any(|&e| e != 0) {
            return Err("V1L stray user subtree".into());
        }
        link = pt[0];
    }
    let mut leaves = std::collections::BTreeSet::new();
    let mut guards = 0;
    for (i, &e) in pt.iter().enumerate() {
        let (rights, want) = match i {
            0 => (5, b),
            2 => (XD|7, b+4096),
            4 => (XD|5, b+8192),
            6 => (XD|7, b+12288),
            8..=133 => {
                let r = (i-8)/9;
                let k = (i-8)%9;
                if k == 8 {
                    if e != 0 { return Err(format!("V1L guard mapped at {i}")); }
                    guards += 1;
                    continue;
                }
                let start = pt[i-k] & PA;
                if !(pool..end).contains(&start) || (start-pool)%32768 != 0 {
                    return Err(format!("V1L block {r} outside pool or misaligned"));
                }
                (if r < 4 { XD|5 } else { XD|7 }, start + k as u64 * 4096)
            }
            _ if e == 0 => continue,
            _ => return Err(format!("V1L nonzero unused PT[{i}]")),
        };
        if e & !(PA|0x60) != rights || e & PA != want || !leaves.insert(want) {
            return Err(format!("V1L rights, address or alias PT[{i}]={e:#x}"));
        }
    }
    if leaves.len() != 116 || guards != 14 { return Err("V1L leaf/guard count".into()); }
    // The 264-byte context occupies 33 qwords. Also check the first trailing word.
    let ctx = xp(b+8192, 34)?;
    if ctx[16] != BASE + 0x6000 || ctx[33] != 0 { return Err("V1L scalar pointer or ctx tail".into()); }
    for r in 0..16 {
        let ptr = if r < 14 { BASE + (8+9*r as u64)*4096 } else { 0 };
        let len = if r < 14 { 4096 } else { 0 };
        if ctx[r] != ptr || ctx[17+r] != len { return Err(format!("V1L ctx region {r}")); }
    }
    let init: [[i64; 8]; 4] = [
        [16384, 65536, -65536, 131072, -131072, 196608, -1, 49152],
        [0, 0, 32768, 0, 65536, 65536, 32768, 0],
        [16384, 0, 16384, -8192, 12288, -4096, 9999, -131072],
        [-16384, 49152, -32768, 32768, -24576, 16384, -9999, 0],
    ];
    for r in 0..14 {
        let addr = pt[8+9*r] & PA;
        for page in 0..8 {
            let data = xp(addr + page*4096, 512)?;
            for (i, &cell) in data.iter().enumerate() {
                let row = page as usize * 512 + i;
                let expected = if r < 4 { (init[r][row%8] + 16*(row/8) as i64) as u64 } else { 0 };
                if cell != expected { return Err(format!("V1L data mismatch r={r} row={row}")); }
            }
        }
    }
    Ok(())
}

impl HostQemuObservation {
    pub fn verify_step10_v1l(&self, orbit: [u64; 3], opt: [u64; 2], k_hv: usize, frozen: bool)
        -> Result<(), String> {
        let v = self.v1.as_ref().ok_or("missing V1L QMP walk")?.as_ref().map_err(Clone::clone)?;
        if v.active || frozen != v.v1l_active || !self.clean_exit || !self.shutdown_event_ok {
            return Err("V1L freeze/shutdown mismatch".into());
        }
        let events: Vec<_> = self.exceptions.iter().filter(|e| e.cr3 == v.v1l).collect();
        let expected = if frozen { 42 } else { 56 + 2 + 2*k_hv + 8*(2+k_hv) };
        if events.len() != expected {
            return Err(format!("V1L {} events, expected {expected}", events.len()));
        }
        // Only synchronous exits must preserve entry registers. IRQ 64 can
        // preempt the prologue, the body, or the epilogue of the second chunk.
        if let Some(e) = events.iter().find(|e| e.cpl != 3 || e.cs != 0x33
            || (e.vec != 64 && (e.rcx != CTX || e.rsp != RSP))) {
            return Err(format!("V1L privilege/context/stack mismatch: {e:x?}"));
        }
        let clean = |i: usize, len: u64, rows: u64| -> Result<(), String> {
            let e = events[i];
            if e.vec != 6 || e.err != 0 || e.ip != BASE + len - 2 || e.rdx != rows || e.cr2.is_some() {
                return Err(format!("V1L UD2 #{i} len={len} rows={rows}, got {e:x?}"));
            }
            Ok(())
        };
        let mut i = 0;
        for n in [8,512,1024,4096] {
            for len in orbit.into_iter().cycle().take(6) { clean(i, len, n)?; i += 1; }
            if frozen && n == 4096 { break; }
            for len in opt.into_iter().cycle().take(6) { clean(i, len, n)?; i += 1; }
        }
        if !frozen {
            for (err, ip, addr) in [(7, BASE+10, BASE+0x8000), (7, BASE, CTX),
                (4, BASE+7, 0x100_0001_0000), (6, BASE+7, 0x100_0008_5000)] {
                let e = events[i];
                if e.vec != 14 || e.err != err || e.ip != ip || e.cr2 != Some(addr) || e.rdx != 4096 {
                    return Err(format!("V1L fault #{i}: {e:x?}"));
                }
                i += 1;
            }
            clean(i, opt[0], 4096)?;
            let irq = events[i+1];
            if irq.vec != 64 || irq.err != 0 || !(BASE..BASE+opt[1]).contains(&irq.ip) {
                return Err(format!("V1L IRQ mismatch {irq:x?}"));
            }
            i += 2;
            for len in opt { clean(i, len, 4096)?; i += 1; }
            for _ in 0..2+2*k_hv { clean(i, 2, 8)?; i += 1; }
            for n in [8,512,1024,4096] {
                for _ in 0..2+k_hv {
                    for len in opt { clean(i, len, n)?; i += 1; }
                }
            }
        }
        if i != events.len() { return Err(format!("unconsumed V1L events after {i}")); }
        println!("  V1L host CR3={:#x} pages={:#x} exact events={i} active={frozen}", v.v1l, v.v1l_pages);
        Ok(())
    }
}

fn allocate_ephemeral_port() -> Result<u16, String> {
    let listener = TcpListener::bind("127.0.0.1:0")
        .map_err(|e| format!("QMP ephemeral port bind failed: {e}"))?;
    let port = listener
        .local_addr()
        .map_err(|e| format!("QMP local_addr failed: {e}"))?
        .port();
    drop(listener);
    Ok(port)
}

fn unescape_json_str(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    let mut chars = raw.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            match chars.next() {
                Some('n') => out.push('\n'),
                Some('r') => out.push('\r'),
                Some('t') => out.push('\t'),
                Some('"') => out.push('"'),
                Some('\\') => out.push('\\'),
                Some('u') => {
                    let hex: String = chars.by_ref().take(4).collect();
                    if let Ok(code) = u32::from_str_radix(&hex, 16) {
                        if let Some(ch) = char::from_u32(code) {
                            out.push(ch);
                        }
                    }
                }
                Some(other) => out.push(other),
                None => break,
            }
        } else {
            out.push(c);
        }
    }
    out
}

fn extract_qmp_return_string(line: &str) -> Option<String> {
    let needle = "\"return\": \"";
    let start = line.find(needle)? + needle.len();
    let bytes = line.as_bytes();
    let mut i = start;
    while i < bytes.len() {
        if bytes[i] == b'\\' {
            i += 2;
            continue;
        }
        if bytes[i] == b'"' {
            return Some(unescape_json_str(&line[start..i]));
        }
        i += 1;
    }
    None
}

fn qmp_hmp(
    writer: &mut TcpStream,
    reader: &mut BufReader<TcpStream>,
    cmd_line: &str,
) -> Result<String, String> {
    let escaped = cmd_line.replace('\\', "\\\\").replace('"', "\\\"");
    let req = format!(
        "{{\"execute\":\"human-monitor-command\",\"arguments\":{{\"command-line\":\"{escaped}\"}}}}\n"
    );
    writer
        .write_all(req.as_bytes())
        .map_err(|e| format!("QMP write `{cmd_line}` failed: {e}"))?;
    let mut line = String::new();
    loop {
        line.clear();
        let n = reader
            .read_line(&mut line)
            .map_err(|e| format!("QMP read `{cmd_line}` failed: {e}"))?;
        if n == 0 {
            return Err(format!("QMP EOF waiting for `{cmd_line}`"));
        }
        if line.contains("\"return\"") {
            if let Some(s) = extract_qmp_return_string(&line) {
                return Ok(s);
            }
            return Ok(String::new());
        }
        if line.contains("\"error\"") {
            return Err(format!("QMP error on `{cmd_line}`: {}", line.trim()));
        }
    }
}

fn parse_hex_after(text: &str, prefix: &str) -> Option<u64> {
    let pos = text.find(prefix)?;
    let rest = text[pos + prefix.len()..].trim_start();
    let rest = rest.strip_prefix("0x").or_else(|| rest.strip_prefix("0X")).unwrap_or(rest);
    let hex_len = rest.bytes().take_while(|b| b.is_ascii_hexdigit()).count();
    if hex_len == 0 {
        return None;
    }
    u64::from_str_radix(&rest[..hex_len], 16).ok()
}

fn parse_desc_table(text: &str, label: &str) -> Option<(u64, u32)> {
    let pos = text.find(label)?;
    let rest = text[pos + label.len()..].trim_start();
    let mut parts = rest.split_whitespace();
    let base_s = parts.next()?;
    let lim_s = parts.next()?;
    let base = u64::from_str_radix(base_s, 16).ok()?;
    let lim = u32::from_str_radix(lim_s, 16).ok()?;
    Some((base, lim))
}

fn parse_xp_values(xp_out: &str) -> Vec<u64> {
    let mut vals = Vec::new();
    for line in xp_out.lines() {
        if let Some(colon) = line.find(':') {
            for tok in line[colon + 1..].split_whitespace() {
                if let Some(hex) = tok.strip_prefix("0x").or_else(|| tok.strip_prefix("0X")) {
                    if let Ok(v) = u64::from_str_radix(hex, 16) {
                        vals.push(v);
                    }
                }
            }
        }
    }
    vals
}

fn parse_tcg_int_log(log_text: &str) -> Result<Vec<TcgException>, String> {
    let mut out = Vec::new();
    let mut lines = log_text.lines().peekable();
    while let Some(line) = lines.next() {
        if !line.contains(" v=") { continue; }
        let missing = || format!("malformed TCG exception: {line}");
        let field = |key| parse_hex_after(line, key).ok_or_else(missing);
        let (cs, ip) = line.split_once(" IP=").and_then(|(_, v)| v.split_once(':')).ok_or_else(missing)?;
        let mut rcx = None;
        let mut rdx = None;
        let mut rsp = None;
        let mut cr3 = None;
        // Stop at the next header even if the current dump is truncated.
        while let Some(row) = lines.next_if(|row| !row.contains(" v=")) {
            if row.starts_with("RAX=") {
                rcx = parse_hex_after(row, " RCX=");
                rdx = parse_hex_after(row, " RDX=");
            } else if row.starts_with("RSI=") {
                rsp = parse_hex_after(row, " RSP=");
            } else if row.starts_with("CR0=") {
                cr3 = parse_hex_after(row, " CR3=");
                break;
            }
        }
        out.push(TcgException {
            vec: u8::try_from(field(" v=")?).map_err(|_| missing())?,
            err: u32::try_from(field(" e=")?).map_err(|_| missing())?,
            cpl: u8::try_from(field(" cpl=")?).map_err(|_| missing())?,
            cr2: parse_hex_after(line, " CR2="),
            cs: u16::from_str_radix(cs, 16).map_err(|_| missing())?,
            ip: u64::from_str_radix(ip.split_whitespace().next().ok_or_else(missing)?, 16).map_err(|_| missing())?,
            rcx: rcx.ok_or_else(missing)?, rdx: rdx.ok_or_else(missing)?,
            rsp: rsp.ok_or_else(missing)?, cr3: cr3.ok_or_else(missing)?,
        });
    }
    Ok(out)
}

// Excerpt from out/qemu-slice6-serial.int.log (unrelated registers omitted).
pub fn check_tcg_parser() -> Result<(), String> {
    let dump = "   238: v=0e e=0004 i=0 cpl=3 IP=0033:000001000000000b pc=000001000000000b SP=002b:0000010000002ff8 CR2=0000010000006000
RAX=0000000000000000 RBX=0000000000000000 RCX=0000010000006000 RDX=0000010000004000
RSI=0000000000000000 RDI=0000000000000000 RBP=0000000000000000 RSP=0000010000002ff8
CR0=80010033 CR2=0000010000006000 CR3=000000000dd95000 CR4=00340e6c";
    let parsed = parse_tcg_int_log(dump)?;
    let [e] = parsed.as_slice() else { return Err("TCG fixture count".into()) };
    if (e.vec, e.err, e.cpl, e.cs, e.ip, e.rcx, e.rdx, e.rsp, e.cr2, e.cr3)
        != (14, 4, 3, 0x33, BASE+11, BASE+0x6000, CTX, RSP, Some(BASE+0x6000), 0xdd95000)
        || parse_tcg_int_log(&format!("{}\n{dump}", dump.lines().next().unwrap())).is_ok() {
        return Err("TCG register parser fixture failed".into());
    }
    Ok(())
}

/// Runs QEMU under the independent host-side QMP + TCG `-d int` oracle.
pub fn run_qemu_with_host_oracle(
    lock: &ToolLock,
    out_dir: &Path,
    esp_subdir: &str,
    log_stem: &str,
    timeout: Duration,
) -> Result<HostQemuObservation, String> {
    let esp_dir = out_dir.join(esp_subdir);
    let serial_log = out_dir.join(format!("{log_stem}.log"));
    let int_log = out_dir.join(format!("{log_stem}.int.log"));
    let _ = fs::remove_file(&serial_log);
    let _ = fs::remove_file(&int_log);

    let port = allocate_ephemeral_port()?;
    let qmp_arg = format!("tcp:127.0.0.1:{port},server=on,wait=off");

    let mut child = Command::new(&lock.qemu_exe()?.path)
        .args([
            "-machine", "q35,kernel-irqchip=split",
            "-device", "intel-iommu",
            "-cpu", "max",
            "-m", "256M",
            "-drive", &format!("if=pflash,format=raw,readonly=on,file={}", lock.ovmf_fd()?.path.display()),
            "-drive", &format!("format=raw,file=fat:rw:{}", esp_dir.display()),
            "-serial", &format!("file:{}", serial_log.display()),
            "-display", "none",
            "-no-reboot",
            "-no-shutdown",
            "-d", "int",
            "-D", &int_log.to_string_lossy(),
            "-qmp", &qmp_arg,
        ])
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .map_err(|e| format!("failed spawning QEMU oracle: {e}"))?;

    let start = Instant::now();
    let mut stream_opt: Option<TcpStream> = None;
    while start.elapsed() < Duration::from_secs(5) {
        if let Ok(s) = TcpStream::connect_timeout(
            &format!("127.0.0.1:{port}").parse().unwrap(),
            Duration::from_millis(200),
        ) {
            stream_opt = Some(s);
            break;
        }
        if let Ok(Some(st)) = child.try_wait() {
            return Err(format!("QEMU exited before QMP connected (status={st})"));
        }
        thread::sleep(Duration::from_millis(40));
    }

    let mut writer = match stream_opt {
        Some(s) => s,
        None => {
            let _ = child.kill();
            let _ = child.wait();
            return Err("QMP failed to connect to QEMU within 5s".into());
        }
    };
    let _ = writer.set_read_timeout(Some(timeout));
    let _ = writer.set_write_timeout(Some(Duration::from_secs(5)));
    let reader_sock = writer
        .try_clone()
        .map_err(|e| format!("QMP socket clone failed: {e}"))?;
    let mut reader = BufReader::new(reader_sock);

    // 1) QMP handshake
    let mut line = String::new();
    reader
        .read_line(&mut line)
        .map_err(|e| format!("QMP greeting read failed: {e}"))?;
    writer
        .write_all(b"{\"execute\":\"qmp_capabilities\"}\n")
        .map_err(|e| format!("QMP capabilities write failed: {e}"))?;
    line.clear();
    reader
        .read_line(&mut line)
        .map_err(|e| format!("QMP capabilities ack failed: {e}"))?;

    // 2) Wait for genuine QEMU SHUTDOWN event (guest-shutdown)
    let mut shutdown_event_ok = false;
    while start.elapsed() < timeout {
        line.clear();
        match reader.read_line(&mut line) {
            Ok(0) => break,
            Ok(_) => {
                if line.contains("\"event\": \"SHUTDOWN\"") || line.contains("\"event\":\"SHUTDOWN\"") {
                    shutdown_event_ok = line.contains("guest-shutdown");
                    break;
                }
            }
            Err(_) => break,
        }
    }

    println!("  QEMU {esp_subdir}: launch to shutdown {}ms (guest_shutdown={shutdown_event_ok})",
        start.elapsed().as_millis());
    let mut obs = HostQemuObservation {
        shutdown_event_ok,
        clean_exit: false,
        cr0: 0,
        cr2: 0,
        cr3: 0,
        cr4: 0,
        efer: 0,
        gdt_base: 0,
        gdt_limit: 0,
        idt_base: 0,
        idt_limit: 0,
        vtd_gsts: 0,
        vtd_rtaddr: 0,
        vtd_root_all_zero: false,
        vtd_irta: 0,
        vtd_irt_all_zero: false,
        dmar_unmapped: false,
        ecam_unmapped: false,
        cr2_unmapped: false,
        exceptions: Vec::new(),
        v1: None,
        serial_diag: String::new(),
    };

    // 3) Inspect frozen architectural/MMU/VT-d state directly from QEMU host monitor!
    if shutdown_event_ok {
        let _ = writer.set_read_timeout(Some(Duration::from_secs(10)));
        if let Ok(regs) = qmp_hmp(&mut writer, &mut reader, "info registers") {
            obs.cr0 = parse_hex_after(&regs, "CR0=").unwrap_or(0);
            obs.cr2 = parse_hex_after(&regs, "CR2=").unwrap_or(0);
            obs.cr3 = parse_hex_after(&regs, "CR3=").unwrap_or(0);
            obs.cr4 = parse_hex_after(&regs, "CR4=").unwrap_or(0);
            obs.efer = parse_hex_after(&regs, "EFER=").unwrap_or(0);
            if let Some((b, l)) = parse_desc_table(&regs, "GDT=") {
                obs.gdt_base = b;
                obs.gdt_limit = l;
            }
            if let Some((b, l)) = parse_desc_table(&regs, "IDT=") {
                obs.idt_base = b;
                obs.idt_limit = l;
            }
        }
        if let Ok(gsts_s) = qmp_hmp(&mut writer, &mut reader, "xp /1wx 0xfed9001c") {
            let vals = parse_xp_values(&gsts_s);
            if let Some(&v) = vals.first() {
                obs.vtd_gsts = v as u32;
            }
        }
        if let Ok(rt_s) = qmp_hmp(&mut writer, &mut reader, "xp /1gx 0xfed90020") {
            let vals = parse_xp_values(&rt_s);
            if let Some(&v) = vals.first() {
                obs.vtd_rtaddr = v;
                if v != 0 && (v & 0xFFF) == 0 {
                    if let Ok(tbl_s) = qmp_hmp(&mut writer, &mut reader, &format!("xp /512gx 0x{v:x}")) {
                        let entries = parse_xp_values(&tbl_s);
                        obs.vtd_root_all_zero = entries.len() == 512 && entries.iter().all(|&x| x == 0);
                    }
                }
            }
        }
        if let Ok(irta_s) = qmp_hmp(&mut writer, &mut reader, "xp /1gx 0xfed900b8") {
            let vals = parse_xp_values(&irta_s);
            if let Some(&v) = vals.first() {
                obs.vtd_irta = v;
                let irt_pa = v & !0xFFFu64;
                if irt_pa != 0 && (v & 0xF) == 7 {
                    if let Ok(tbl_s) = qmp_hmp(&mut writer, &mut reader, &format!("xp /512gx 0x{irt_pa:x}")) {
                        let entries = parse_xp_values(&tbl_s);
                        obs.vtd_irt_all_zero = entries.len() == 512 && entries.iter().all(|&x| x == 0);
                    }
                }
            }
        }
        if let Ok(s) = qmp_hmp(&mut writer, &mut reader, "gva2gpa 0xfed90000") {
            obs.dmar_unmapped = s.contains("Unmapped");
        }
        if let Ok(s) = qmp_hmp(&mut writer, &mut reader, "gva2gpa 0xe0000000") {
            obs.ecam_unmapped = s.contains("Unmapped");
        }
        if obs.cr2 != 0 {
            if let Ok(s) = qmp_hmp(&mut writer, &mut reader, &format!("gva2gpa 0x{:x}", obs.cr2)) {
                obs.cr2_unmapped = s.contains("Unmapped");
            }
        }
        if matches!(esp_subdir, "esp" | "esp-v1-active" | "esp-v1l-active") {
            let map = out_dir.join(format!("kernel-{esp_subdir}.map"));
            obs.v1 = Some(inspect_v1_tables(&obs, &map, esp_subdir == "esp-v1-active", esp_subdir == "esp-v1l-active",
                &mut writer, &mut reader));
        }
        let _ = writer.write_all(b"{\"execute\":\"quit\"}\n");
    } else {
        let _ = child.kill();
    }
    drop(reader);
    drop(writer);

    let wait_start = Instant::now();
    while wait_start.elapsed() < Duration::from_secs(5) {
        if let Ok(Some(st)) = child.try_wait() {
            obs.clean_exit = st.code() == Some(0);
            break;
        }
        thread::sleep(Duration::from_millis(25));
    }
    if !obs.clean_exit {
        let _ = child.kill();
        let _ = child.wait();
    }

    let int_txt = fs::read_to_string(&int_log).unwrap_or_default();
    obs.exceptions = parse_tcg_int_log(&int_txt)?;
    obs.serial_diag = fs::read_to_string(&serial_log).unwrap_or_default();
    Ok(obs)
}
