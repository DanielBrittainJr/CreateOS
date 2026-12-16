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
#[path="nvme_oracle.rs"]
pub(crate) mod nvme_oracle;

#[derive(Debug, Clone)]
pub struct TcgException {
    pub vec: u8,
    pub err: u32,
    pub cpl: u8,
    pub cr2: Option<u64>,
    pub cs: u16,
    pub ip: u64,
    pub rax: u64,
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
    pub tpm2_mmio_uc_ok: bool,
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

    /// Independent host-side QMP + TCG oracle for `createos-prod.efi` (Microkernel v2 Phase 2).
    /// Independently verifies ALL silicon seals PLUS genuine TCG `-d int` Ring-3 `int 0x80` syscalls
    /// (`>= 14` across 5 Ring-3 domains), cross-domain `#PF` (`err=4, cr2=0x100_0000_6000`),
    /// DisplayServer crash `W^X` `#PF` (`err=7, cr2=0x100_0000_0000`), Factotum crypto/TPM2/LBA-wall/CoW,
    /// zero-copy surface commit, zero-pixel-read WM, and trusted-path HID lock!
    pub fn verify_prod_phase2_host_oracle(&self) -> Result<(usize, usize), String> {
        if !self.shutdown_event_ok || !self.clean_exit {
            return Err(format!(
                "PROD HOST ORACLE: missing genuine QMP guest-shutdown or non-zero exit (shutdown={}, clean_exit={})",
                self.shutdown_event_ok, self.clean_exit
            ));
        }
        let cr0_req = (1u64 << 31) | (1u64 << 16) | (1u64 << 5) | 1u64;
        if (self.cr0 & cr0_req) != cr0_req {
            return Err(format!("PROD HOST ORACLE: CR0=0x{:x} missing PG/WP/NE/PE", self.cr0));
        }
        let cr4_req = (1u64 << 21) | (1u64 << 20) | (1u64 << 18) | (1u64 << 11) | (1u64 << 5);
        let cr4_forbid = (1u64 << 17) | (1u64 << 12) | (1u64 << 7);
        if (self.cr4 & cr4_req) != cr4_req || (self.cr4 & cr4_forbid) != 0 {
            return Err(format!(
                "PROD HOST ORACLE: CR4=0x{:x} failed SMEP/SMAP/UMIP/OSXSAVE/!PGE/!PCIDE/!LA57",
                self.cr4
            ));
        }
        let efer_req = (1u64 << 11) | (1u64 << 10) | (1u64 << 8);
        if (self.efer & efer_req) != efer_req || (self.efer & 1u64) != 0 {
            return Err(format!("PROD HOST ORACLE: EFER=0x{:x} failed NXE/LMA/LME/!SCE", self.efer));
        }
        if self.gdt_limit != 0x37 || self.gdt_base == 0 {
            return Err(format!("PROD HOST ORACLE: GDT base=0x{:x} limit=0x{:x} != 0x37", self.gdt_base, self.gdt_limit));
        }
        if self.idt_limit != 0x0fff || self.idt_base == 0 {
            return Err(format!("PROD HOST ORACLE: IDT base=0x{:x} limit=0x{:x} != 0xfff", self.idt_base, self.idt_limit));
        }
        let vtd_req = 0xC700_0000u32;
        if (self.vtd_gsts & vtd_req) != vtd_req || (self.vtd_gsts & (1u32 << 23)) != 0 {
            return Err(format!("PROD HOST ORACLE: VT-d GSTS=0x{:08x} failed seal check", self.vtd_gsts));
        }
        if self.vtd_rtaddr == 0 || (self.vtd_rtaddr & 0xFFF) != 0 || !self.vtd_root_all_zero {
            return Err(format!("PROD HOST ORACLE: VT-d RTADDR=0x{:x} root_all_zero={} failed", self.vtd_rtaddr, self.vtd_root_all_zero));
        }
        if (self.vtd_irta & 0xF) != 7 || !self.vtd_irt_all_zero {
            return Err(format!("PROD HOST ORACLE: VT-d IRTA=0x{:x} irt_all_zero={} failed", self.vtd_irta, self.vtd_irt_all_zero));
        }
        if !self.dmar_unmapped {
            return Err("PROD HOST ORACLE: DMAR MMIO 0xfed90000 still mapped in active CR3".into());
        }
        if !self.ecam_unmapped {
            return Err("PROD HOST ORACLE: PCIe ECAM 0xe0000000 still mapped in active CR3".into());
        }
        if !self.tpm2_mmio_uc_ok {
            return Err("PROD HOST ORACLE: TPM2 MMIO 0xfed40000..0xfed45000 failed QMP 4K UC PTE walk".into());
        }
        // Phase 2 prod microkernel must suffer ZERO Ring-0 CPU exceptions (vec < 32).
        let r0_faults = self.exceptions.iter().filter(|e| e.cpl == 0 && e.vec < 32).count();
        if r0_faults != 0 {
            return Err(format!("PROD HOST ORACLE: observed {r0_faults} unexpected Ring-0 CPU exceptions"));
        }
        // Independent TCG `-d int` verification of genuine CPL=3 Ring-3 syscalls & hardware faults!
        let r3_syscalls = self.exceptions.iter()
            .filter(|e| e.cpl == 3 && e.cs == 0x33 && e.vec == 0x80)
            .count();
        if r3_syscalls < 14 {
            return Err(format!(
                "PROD HOST ORACLE: expected >= 14 genuine CPL=3 int 0x80 syscalls in TCG log, observed {r3_syscalls}"
            ));
        }
        let cross_dom_pf = self.exceptions.iter().any(|e| {
            e.cpl == 3 && e.cs == 0x33 && e.vec == 14 && e.err == 4 && e.cr2 == Some(0x100_0000_6000)
        });
        if !cross_dom_pf {
            return Err("PROD HOST ORACLE: TCG did not observe genuine CPL=3 cross-domain #PF (vec=14 err=4 cr2=0x10000006000)".into());
        }
        let wx_pf = self.exceptions.iter().any(|e| {
            e.cpl == 3 && e.cs == 0x33 && e.vec == 14 && e.err == 7 && e.cr2 == Some(0x100_0000_0000)
        });
        if !wx_pf {
            return Err("PROD HOST ORACLE: TCG did not observe genuine CPL=3 W^X #PF (vec=14 err=7 cr2=0x10000000000)".into());
        }
        let r3_pfs = self.exceptions.iter().filter(|e| e.cpl == 3 && e.vec == 14).count();
        if self.serial_diag.contains("FATAL") || self.serial_diag.contains("PANIC") {
            return Err("PROD HOST ORACLE: serial log reported FATAL/PANIC".into());
        }
        for marker in [
            "BOOT_MODE: prod_microkernel_v2_phase2",
            "SHA256_NIST: OK",
            "TPM2_MMIO_UC: OK base=0xfed40000 pages=5",
            "PROD_SECRET_HYGIENE: OK",
            "PROD_HEARTBEAT: OK",
            "PROD_FACTOTUM_CRYPTO: OK dev_io=1 rfc8439=1 ct16=1 nonce_mono=1 rfc7693_9106=1 slab64m=1",
            "PROD_LBA_WALL_COW: OK crc32=1 first=40960 last=65495 bad_writes_rej=9 bad_opcs_rej=4 vtd_asym=1 cow_powercut=1 clear_bytes=0",
            "PROD_TPM2_AEM: OK acpi=0 degraded_no_tpm=1 aem_verified=0 wire=1 policy_zero=1 rollback_blk=1",
            "PROD_RING3_IPC_XSAVE: OK syscalls=13 ipc_sender=3 ipc_tag=0x51a0 ai_dev_denied=1 xmm_zero_leak=1 xmm_preserved=1 hid_lock_deny=1",
            "PROD_DISPLAY_SPLIT: OK zero_copy_ro=1 wm_zero_px=1 ai_zero_px=1 clip_y36=1 dispsrv_magic=1",
            "PROD_RING3_CROSS_DOM_PF: OK vec=14 err=4 cr2=0x10000006000 dom4_withheld=1 dom0_ok=1 dom3_ok=1 dom6_ok=1",
            "PROD_RING3_WX_PF: OK vec=14 err=7 cr2=0x10000000000 dom5_withheld=1 displaygate_alive=1",
            "PROD_REVOKE_NONLEAKAGE: OK dom4_revoked=1 dom4_gen=2 hw_pml4_zero=1 factotum_if=1",
            "=== CREATEOS MICROKERNEL V2 PHASE2 PROD COMPLETE ===",
        ] {
            if !self.serial_diag.contains(marker) {
                return Err(format!("PROD HOST ORACLE: missing marker `{marker}`"));
            }
        }
        let hwm = self
            .serial_diag
            .lines()
            .find_map(|s| s.strip_prefix("PROD_KSTACK_HWM: ")?.trim().parse::<u64>().ok());
        if !matches!(hwm, Some(1..=8600)) {
            return Err(format!("PROD HOST ORACLE: invalid PROD_KSTACK_HWM={hwm:?} (must be 1..=8600)"));
        }
        Ok((r3_syscalls, r3_pfs))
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
    wide: Option<u8>,
    mixed: bool,
    flagship: bool,
    cache_fault: bool,
    dom1: u64,
    dom2: u64,
}

// Walk the live kernel CR3 independently of the guest's seal assertions.
// Require ordinary supervisor table links all the way to a 4 KiB identity
// leaf. Only the leaf's hardware A/D bits may vary.
fn inspect_v1l_seals(cr3: u64, root: u64,
    xp: &mut impl FnMut(u64, usize) -> Result<Vec<u64>, String>) -> Result<(), String> {
    let mut leaves = [0u64; 9];
    for (i, leaf) in leaves.iter_mut().enumerate() {
        let index = i + 1;
        let va = root + index as u64 * 4096;
        let mut table = cr3;
        for shift in [39, 30, 21] {
            let link = xp(table + ((va >> shift) & 511) * 8, 1)?[0];
            if link & !PA != 0x23 || link & PA == 0 {
                return Err(format!("V1L_PT[{index}] invalid kernel link shift={shift} entry={link:#x}"));
            }
            table = link & PA;
        }
        *leaf = xp(table + ((va >> 12) & 511) * 8, 1)?[0];
        if *leaf & !0x60 != (va | XD | 1) {
            return Err(format!("V1L_PT[{index}] kernel CR3={cr3:#x} VA={va:#x} PTE={:#x} expected identity 4 KiB S_RO XD", *leaf));
        }
    }
    println!("  V1L_PT[1..=9] kernel CR3={cr3:#x} root={root:#x} S_RO XD 4 KiB identity PTEs={leaves:x?}");
    Ok(())
}

// QMP reports GDTR and IDTR, not the address of the kernel's XSAVE
// buffer. Relocate this exact variant's /map against GDTR, cross-check
// IDTR and independently check the expected roots in TCG dumps.
fn inspect_v1_tables(obs: &HostQemuObservation, map: &Path, image: &str, wide: Option<u8>,
    writer: &mut TcpStream, reader: &mut BufReader<TcpStream>) -> Result<V1Tables, String> {
    let active = image == "esp-v1-active";
    let cache_fault = image == "esp-v1l-cache-fault";
    let mixed = image == "esp-v1l-mixed";
    let flagship = image == "esp-v1l-flagship";
    let v1l_active = matches!(wide,Some(0|1|4|7|11|15|17..=32|34|36)) || wide.is_some_and(|p|p>=38 && p%2==0) || mixed || flagship || image == "esp-v1l-active";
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
        v1l: relocate("6V1L_PT")?, v1l_pages: relocate("9V1L_PAGES")?, v1l_active, wide, mixed, flagship, cache_fault };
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
    if obs.cr3 != relocate("6paging4PML4")? {
        return Err(format!("V1L seal walk needs kernel CR3, got {:#x}", obs.cr3));
    }
    inspect_v1l_seals(obs.cr3, v.v1l, &mut xp)?;
    if let Some(phase @ 38..=67)=wide {
        inspect_v1l_tables(&v,obs.cr3,pages,&mut used,false,&mut xp)?;
        inspect_app(&v,phase,&mut xp)?;
    } else if let Some(phase @ 5..=37)=wide {
        inspect_v1l_tables(&v,obs.cr3,pages,&mut used,false,&mut xp)?;
        inspect_typed(&v,phase,&mut xp)?;
    } else if let Some(phase) = wide { inspect_unified(&v,obs.cr3,pages,&mut used,phase,&mut xp)?; }
    else if v.flagship { inspect_engine(&v, obs.cr3, pages, &mut used, &mut xp)?; }
    else { inspect_v1l_tables(&v, obs.cr3, pages, &mut used, true, &mut xp)?; }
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
const CACHE_SLOTS: u64 = 8;
// main.rs compares this entire file with a fresh blockc emission before boot.
// Parse only the named byte array, independently of guest-reported lengths or hashes.
pub const HOST_BLOBS: &str = include_str!("../../kernel/core/src/beat_v1_blobs.rs");
pub const HOST_FLAGSHIPS: &str = include_str!("../../kernel/core/src/beat_v1l_flagship_blobs.rs");

pub(crate) fn expected_cache(table: &str, count: usize) -> Result<Vec<Vec<u8>>, String> {
    let key = format!("pub static {table}_CHUNK_BYTES: [&[u8]; {count}] = [\n");
    let file = match table {
        "CREATE_ENGINE" | "FASTCUT" | "HOSTILE" => HOST_FLAGSHIPS,
        _ => HOST_BLOBS,
    };
    let src = file.replace("\r\n", "\n");
    let (_, tail) = src.split_once(&key).ok_or("missing host chunk table")?;
    let (body, _) = tail.split_once("\n];").ok_or("unterminated host chunk table")?;
    let mut chunks = Vec::new();
    for chunk in body.split("    &[\n").skip(1) {
        let (raw, rest) = chunk.split_once("    ],").ok_or("unterminated host chunk")?;
        if !rest.trim().is_empty() { return Err("unexpected host table syntax".into()); }
        let bytes: Vec<u8> = raw.split(',').map(str::trim).filter(|s| !s.is_empty()).map(|val| {
            let digits = val.strip_prefix("0x").ok_or("bad host chunk byte")?;
            u8::from_str_radix(digits, 16).map_err(|_| "invalid host hex")
        }).collect::<Result<_,_>>()?;
        if !(2..=4096).contains(&bytes.len()) { return Err("bad host chunk length".into()); }
        chunks.push(bytes);
    }
    if chunks.len() != count || count > CACHE_SLOTS as usize {
        return Err("wrong host chunk count".into());
    }
    Ok(chunks)
}

fn inspect_cache(cr3: u64, base: u64, chunks: &[Vec<u8>], report: bool,
    xp: &mut impl FnMut(u64, usize) -> Result<Vec<u64>, String>) -> Result<(), String> {
    use crate::sha256::{sha256_bytes, to_hex};
    for c in 0..CACHE_SLOTS {
        let va = base + c*4096;
        let mut table = cr3;
        for shift in [39, 30, 21] {
            let link = xp(table + ((va >> shift) & 511)*8, 1)?[0];
            if link & !PA != 0x23 || link & PA == 0 {
                return Err(format!("O2 cache[{c}] bad kernel link {link:#x} shift={shift}"));
            }
            table = link & PA;
        }
        let leaf = xp(table + ((va >> 12) & 511)*8, 1)?[0];
        if leaf & !0x60 != (va | XD | 1) {
            return Err(format!("O2 cache[{c}] expected identity S_RO XD 4 KiB VA={va:#x} PTE={leaf:#x}"));
        }
        let page: Vec<u8> = xp(va, 512)?.into_iter().flat_map(u64::to_le_bytes).collect();
        if let Some(chunk) = chunks.get(c as usize) {
            let mut expected = [0xcc; 4096];
            expected[..chunk.len()].copy_from_slice(chunk);
            let actual = sha256_bytes(&page);
            let want = sha256_bytes(&expected);
            if actual != want || page[..] != expected {
                return Err(format!("O1 cache[{c}] full-page SHA-256/padding mismatch expected={} actual={}",
                                   to_hex(&want), to_hex(&actual)));
            }
            if report { println!("  O1 cache[{c}] PA={va:#x} len={} SHA256(page)={} CC tail OK",
                     chunk.len(), to_hex(&actual)); }
        } else if page.iter().any(|&b| b != 0xcc) {
            return Err(format!("O1/O8 empty cache[{c}] not all CC"));
        }
    }
    if report { println!("  O1/O2/O8 cache base={base:#x} installed={} scrubbed={} 8/8 S_RO XD identity",
             chunks.len(), CACHE_SLOTS as usize - chunks.len()); }
    Ok(())
}

// Walk every reachable branch, including supervisor mappings. Restrict traversal
// to the eleven owned tables per domain, rejecting large pages and shared subtrees.
fn no_cache_aliases(v: &V1Tables, report: bool,
    xp: &mut impl FnMut(u64, usize) -> Result<Vec<u64>, String>) -> Result<(), String> {
    let cache = v.v1l_pages..v.v1l_pages + CACHE_SLOTS*4096;
    let mut mapped = None;
    for root in [v.dom1, v.dom2, v.root, v.v1l] {
        let mut todo = vec![(root, 39u32, 0u64)];
        let mut seen = std::collections::BTreeSet::new();
        while let Some((table, shift, prefix)) = todo.pop() {
            if !(root..root+11*4096).contains(&table) || !seen.insert(table) || cache.contains(&table) {
                return Err(format!("O3 foreign, aliased or repeated domain table {table:#x}"));
            }
            for (i, entry) in xp(table, 512)?.into_iter().enumerate() {
                if entry & 1 == 0 { continue; }
                let pa = entry & PA;
                let va = prefix | ((i as u64) << shift);
                if shift > 12 {
                    if entry & 0x80 != 0 { return Err("O3 unexpected domain large page".into()); }
                    todo.push((pa, shift - 9, va));
                } else if cache.contains(&pa) {
                    if !v.v1l_active || root != v.v1l || table != v.v1l+10*4096
                        || va != BASE || mapped.replace(pa).is_some() {
                        return Err(format!("O3 cache alias root={root:#x} VA={va:#x} PA={pa:#x} PT[{i}]"));
                    }
                }
            }
        }
    }
    if report { println!("  O3 cache checked against four domain roots, PT[0] PA={mapped:x?}"); }
    Ok(())
}

// Independent expected bytes for the resident mixed-table probe. The guest
// cannot supply a hash, lengths, block numbers or the expected sentinel.
const MIXED_CODE: [u8; 81] = [
    0x4c,0x8b,0x49,72, 0x4c,0x8b,0x51,120, 0x4c,0x8b,0x99,128,0,0,0,
    0x49,0xc7,0xc0,0,2,0,0, 0x48,0xc7,0xc0,55,0,0,0,
    0x49,0xff,0xc8, 0x4b,0x89,4,0xc1, 0x4b,0x89,4,0xc2,
    0x4b,0x89,0x84,0xc2,0,0x10,0,0, 0x75,0xeb,
    0x49,0xc7,0x83,0x58,1,0,0,0,0,0,0, 0x49,0xc7,0x83,0x88,1,0,0,5,0,0,0,
    0x49,0x8b,0x83,0x88,1,0,0, 0x0f,0x0b,
];

fn inspect_shortened(pool: u64, phase: &str,
    xp: &mut impl FnMut(u64, usize) -> Result<Vec<u64>, String>) -> Result<(), String> {
    for (block, rows, pages) in [(8, 0, 1), (9, 5, 2)] {
        for page in 0..pages {
            let addr = pool + (8 * block + page) * 4096;
            for (i, &word) in xp(addr, 512)?.iter().enumerate() {
                let slot = page * 512 + i as u64;
                let want = if slot < rows { 55 } else { 0 };
                if word != want {
                    return Err(format!("C1 {phase} block={block} slot={slot} expected={want} got={word}"));
                }
            }
        }
    }
    println!("  C1 {phase} prefix 5/5 intact and tails [0,512) + [5,1024) zero (1531/1531 i64)");
    Ok(())
}


// Derive the entire first uniform beat independently from the workload.
// Stable sort by key is intentionally different from the guest's counting sort.
// Keep the physical page tails in this comparison, not just the live slices.
fn engine_columns() -> Vec<Vec<u64>> {
    let mut c: Vec<Vec<u64>> = (0..32)
        .map(|r| vec![0; if r >= 16 { 0 } else if matches!(r,10|14) { 512 } else { 4096 }]).collect();
    let mut ids = Vec::new();
    let mut draw = 0;
    for i in 0..4096 {
        let j = i as i64;
        let px = (j%16*16+8)*65536;
        let py = (j/16%16*16+8)*65536;
        let vx = (j%17-8)*2048;
        let vy = (j%13-6)*4096;
        let hp = j%13-1;
        let x = px+vx;
        let y = py+vy;
        let bin = (x/1048576 + 16*(y/1048576)) as usize;
        for (r,value) in [px,py,vx,vy,hp,x,y,vx*255 >> 8,vy*255 >> 8,(hp-1).max(0)].into_iter().enumerate() {
            c[r][i] = value as u64;
        }
        let visible = hp > 1 && x < 192*65536 && y < 160*65536;
        if visible { c[12][draw] = i as u64; draw += 1; }
        c[13][i] = i as u64;
        c[15][i] = visible as u64;
        ids.push((bin,i));
    }
    ids.sort_unstable();
    for (rank,(bin,id)) in ids.into_iter().enumerate() {
        // Each cell in this distribution has exactly 16 entries.
        c[10][bin] = bin as u64*16;
        c[11][rank] = id as u64;
        c[14][bin] = rank as u64+1;
    }
    c
}

// A planted wrong word must be rejected by the same comparison as real RAM.
// Replay reads from an immutable copy of this stop, never write the guest.
fn inspect_engine(v: &V1Tables, kernel_cr3: u64, pages: u64,
    used: &mut std::collections::BTreeSet<u64>,
    xp: &mut impl FnMut(u64, usize) -> Result<Vec<u64>, String>) -> Result<(), String> {
    let mut ram = std::collections::BTreeMap::new();
    let original = used.clone();
    inspect_v1l_tables(v, kernel_cr3, pages, used, true, &mut |addr,n| {
        let words = xp(addr,n)?;
        ram.insert((addr,n),words.clone());
        Ok(words)
    })?;
    let b = v.v1l_pages;
    let pt = v.v1l + 10*4096;
    let pool = b + 11*4096;
    for (addr, word, error) in [
        (b+5*4096, 0, "O1 cache[5]"),
        (b+6*4096, 511, "O1/O8 empty cache[6]"),
        (pt, 8+10*9+1, "V1L guard mapped"),
        (pt, 8+9*9+7, "V1L rights"),
        (pt, 8+15*9+8, "V1L guard mapped"),
        (b+10*4096, 34+12, "V1L active scalar"),
        (pool+11*32768, 511, "V1L data mismatch r=11"),
        (pool+12*32768+7*4096, 511, "V1L data mismatch r=12"),
        (pool+10*32768, 256, "V1L data mismatch r=10"),
    ] {
        let mut hit = false;
        let check = inspect_v1l_tables(v, kernel_cr3, pages, &mut original.clone(), false, &mut |a,n| {
            let mut vals = ram.get(&(a,n)).ok_or("unexpected replay address")?.clone();
            if a == addr && n == 512 { vals[word] ^= 1; hit = true; }
            Ok(vals)
        });
        if !hit || !matches!(check, Err(ref msg) if msg.starts_with(error)) {
            return Err(format!("flagship RAM control {error} escaped or wrong rejection {check:?}"));
        }
    }
    println!("  CreateEngine QMP 16 regions, 118 leaves, 16 guards, 4096/256 capacities, all outputs and scratch, C1 draw[1477..4096] and offsets[256..512] zero. Nine RAM mutations rejected.");
    Ok(())
}

// Oracle #9. The mixed boot first stops five times for the unified snapshot, then 33 times for typed data and control programs.
// Expected allocation and byte contents come from the host fixture.
pub(crate) const WIDE_CODE: [u8; 74] = [
    0x4c,0x8b,0x89,0x80,1,0,0, 0x49,0xc7,0x41,80,55,0,0,0,
    0x4c,0x8b,0x81,128,0,0,0, 0x41,0xc6,0,214, 0x45,0x0f,0xb6,0x10, 0x45,0x0f,0xb6,0xda,
    0x49,0x39,0xd3, 0x49,0x0f,0x42,0xc3, 0x48,0x0f,0x4c,0xf0, 0x48,0x0f,0x4e,0xfe,
    0x4c,0x39,0xda, 0x4c,0x0f,0x43,0xe7, 0x4d,0x0f,0x4d,0xec, 0x4d,0x0f,0x4f,0xf5,
    0x45,0x88,0x70,1, 0x49,0x8b,0x41,80,0x0f,0x0b,
];

fn wide_block(phase: u8, r: usize) -> u64 {
    let i = r as u64;
    match (phase,r) {
        (0,0..=15) => i,
        (0,_) => 32+i-16,
        (1,0) => 32,
        (4,0) => 47,
        (_,1..=15) => i-1,
        _ => i,
    }
}

fn wide_word(phase: u8, m: u64, row: usize) -> u64 {
    if m < 16 { (m+1)*10000+row as u64 }
    else if m == 47 && phase >= 3 { if row < 5 { 90000+row as u64 } else { 0 } }
    else if (m == 47 || m == 31) && row == 10 { 55 }
    else { 0 }
}

fn inspect_unified(v: &V1Tables, cr3: u64, pages: u64,
    used: &mut std::collections::BTreeSet<u64>, phase: u8,
    xp: &mut impl FnMut(u64,usize) -> Result<Vec<u64>,String>) -> Result<(),String> {
    let pool = v.v1l_pages + 11*4096;
    let mut cache = std::collections::BTreeMap::new();
    let mut reader = |a,n| {
        if let Some(data) = cache.get(&(a,n)) { return Ok(Vec::<u64>::clone(data)); }
        let data = xp(a,n)?;
        cache.insert((a,n),data.clone());
        Ok(data)
    };
    let mut prior = used.clone();
    inspect_v1l_tables(v,cr3,pages,used,true,&mut reader)?;
    // This probe never touches the user stack. Revoke clears the CTX too.
    for i in 8..if v.v1l_active { 9 } else { 10 } {
        if reader(v.v1l_pages + i*4096,512)?.iter().any(|&x| x != 0) {
            return Err(format!("O9 nonzero private page {i}"));
        }
    }
    let mut carried = Vec::new();
    for m in 0..48 {
        for page in 0..8 {
            let pa = pool+(8*m+page)*4096;
            let data = reader(pa,512)?;
            // At the first stop only blocks 16..31 have no defined contents.
            for (i,word) in data.into_iter().enumerate() {
                let row = page as usize*512+i;
                if m < 15 { carried.extend_from_slice(&word.to_le_bytes()); }
                if phase == 0 && (16..32).contains(&m) { continue; }
                if word != wide_word(phase,m,row) {
                    return Err(format!("O9 physical mismatch phase={phase} block={m} row={row} got={word}"));
                }
            }
        }
    }
    if phase == 0 {
        let mut touched = false;
        let bad = inspect_v1l_tables(v,cr3,pages,&mut prior,false,&mut |a,n| {
            let mut data = reader(a,n)?;
            if a == pool+47*32768+7*4096 && n == 512 { data[511] ^= 1; touched = true; }
            Ok(data)
        });
        if !touched || !matches!(bad,Err(ref e) if e.contains("V1L data mismatch r=31 row=4095")) {
            return Err(format!("M52 region 31 corruption escaped: {bad:?}"));
        }
        println!("  M52 independent r31 final-word corruption rejected");
    }
    let digest = crate::sha256::to_hex(&crate::sha256::sha256_bytes(&carried));
    println!("  O9 phase={phase} walked 48 blocks, carried 15 PA={pool:#x}..{:#x} SHA256={digest} block47 PA={:#x} row10={}",
             pool+15*32768,pool+47*32768,wide_word(phase,47,10));
    Ok(())
}

fn inspect_v1l_tables(
    v: &V1Tables, kernel_cr3: u64, v1_pages: u64, used: &mut std::collections::BTreeSet<u64>, report: bool,
    xp: &mut impl FnMut(u64, usize) -> Result<Vec<u64>, String>,
) -> Result<(), String> {
    let b = v.v1l_pages;
    let end = b + 395*4096;
    let stack = b + CACHE_SLOTS*4096;
    let pool = stack + 3*4096;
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
    if root[0] != ((v.v1l + 4096) | 0x23)
        || root.iter().enumerate().any(|(i,&e)| i != 0 && !(i == 2 && v.v1l_active) && e != 0) {
        return Err(format!("V1L PML4 invalid, link={:#x}", root[2]));
    }
    let typed=v.wide.filter(|&p|(5..=37).contains(&p)).map(typed_phase);
    let app=v.wide.filter(|&p|p>=38).map(|p|((p-38)/2) as usize);
    let chunks = if let Some(g)=app {CASES[g].chunks.iter().map(|b|b.to_vec()).collect()}
    else if let Some((g,step))=typed {
        if step>=2 {typed_images()?[g].clone()} else {Vec::new()}
    } else if v.wide.is_some() { vec![WIDE_CODE.to_vec()] }
        else if v.mixed { vec![MIXED_CODE.to_vec()] }
        else if v.flagship { expected_cache("CREATE_ENGINE",6)? }
        else if v.v1l_active { expected_cache("OPT", 2)? }
        else if v.cache_fault { expected_cache("ORBIT", 3)? }
        else { Vec::new() };
    inspect_cache(kernel_cr3, b, &chunks, report && v.wide.is_none(), xp)?;
    no_cache_aliases(v, report, xp)?;
    // The two sealed links remain live even while the root is unlinked.
    let mut link = root[2];
    let mut pt = Vec::new();
    for level in 8..=10 {
        let addr = v.v1l + level*4096;
        if (level != 8 || v.v1l_active) && link != (addr | 0x27) {
            return Err(format!("V1L bad link {level}: {link:#x}"));
        }
        pt = xp(addr, 512)?;
        if level < 10 && pt[1..].iter().any(|&e| e != 0) {
            return Err("V1L stray user subtree".into());
        }
        link = pt[0];
    }
    if !v.v1l_active {
        if let Some((i, &e)) = pt.iter().enumerate().find(|(_, e)| **e != 0) {
            return Err(format!("O5 inactive V1L PT[{i}]={e:#x} not cleared"));
        }
        let scalar = xp(stack + 8192, 512)?;
        if let Some(i) = scalar.iter().position(|&word| word != 0) {
            return Err(format!("W9 inactive scalar word {i} nonzero"));
        }
        println!("  O5 inactive PML4[2]=0 and 512/512 user entries zero, W9 scalar 4096/4096 bytes zero");
        if !v.active && !v.cache_fault && v.wide.is_none() { inspect_shortened(pool, "published", xp)?; }
        return Ok(());
    }
    // Distinguish an absent region from a mapped empty region. Derive
    // expected page counts from the host fixture, never from the live PTEs.
    let (ro, rw, lens): (u32, u32, [usize; 32]) = if let Some(g)=app {
        let c=&CASES[g];
        ((1u32<<c.ro)-1,((1u32<<c.rw)-1)<<16,c.lens.map(usize::from))
    } else if let Some((g,_))=typed {
        let lengths=std::array::from_fn(|r|reference::layout(g,r).map_or(0,|x|x.1));
        match g {
            0..=2=>(0xf,0x70000,lengths),3..=9=>(0x1f,0xff00_0000,lengths),
            10..=12=>(1,0x10000,lengths),13..=17=>(3,0x70000,lengths),_=>(7,0x70000,lengths)
        }
    } else if let Some(phase) = v.wide {
        (0xffff, 0xffff0000, std::array::from_fn(|r| if phase == 4 && r == 0 { 5 } else { 4096 }))
    } else if v.mixed {
        (0xff, 0x8200, [8,64,513,0,512,1,4095,4096,0,8,0,0,0,0,0,513,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])
    } else if v.flagship {
        (0x001f, 0xffe0, std::array::from_fn(|r| if r >= 16 { 0 } else if matches!(r,10|14) { 256 } else { 4096 }))
    } else {
        (15, 0x3ff0, std::array::from_fn(|r| if r < 14 { 4096 } else { 0 }))
    };
    let mask = ro | rw;
    let pages: [usize; 32] = std::array::from_fn(|r| {
        if mask & (1 << r) == 0 { 0 } else { (lens[r]*app.map_or_else(||typed.map_or(8,|(g,_)|reference::layout(g,r).unwrap().0),|g|CASES[g].widths[r] as usize)).div_ceil(4096).max(1) }
    });
    if pt[296..512].iter().any(|&e| e != 0) { return Err("V1L unused PT suffix".into()); }
    let mut leaves = std::collections::BTreeSet::new();
    let mut guards = 0;
    for (i, &e) in pt.iter().enumerate() {
        let (rights, want) = match i {
            0 => (5, if typed.is_some()||app.is_some() { b+(chunks.len() as u64-1)*4096 }
                else if v.flagship { b + 5*4096 } else { b }),
            2 => (XD|7, stack),
            4 => (XD|5, stack+4096),
            6 => (XD|7, stack+8192),
            8..=295 => {
                let r = (i-8)/9;
                let k = (i-8)%9;
                if k >= pages[r] {
                    if e != 0 { return Err(format!("V1L guard mapped at {i}")); }
                    if k == 8 && pages[r] != 0 { guards += 1; }
                    continue;
                }
                let start = pt[i-k] & PA;
                if !(pool..end).contains(&start) || (start-pool)%32768 != 0 {
                    return Err(format!("V1L block {r} outside pool or misaligned"));
                }
                let bit = 1u32 << r;
                let ordinal = (mask & (bit - 1)).count_ones() as u64;
                let block = if let Some(g)=app {app_frame(g,r)}else if typed.is_some() {r as u64} else {v.wide.map_or(ordinal, |phase| wide_block(phase,r))};
                if start != pool + block*32768 { return Err(format!("V1L unexpected block r={r}")); }
                (if ro & bit != 0 { XD|5 } else { XD|7 }, start + k as u64 * 4096)
            }
            _ if e == 0 => continue,
            _ => return Err(format!("V1L nonzero unused PT[{i}]")),
        };
        if e & !(PA|0x60) != rights || e & PA != want || !leaves.insert(want) {
            return Err(format!("V1L rights, address or alias PT[{i}]={e:#x}"));
        }
    }
    if leaves.len() != 4 + pages.iter().sum::<usize>() || guards != mask.count_ones() {
        return Err("V1L leaf/guard count".into());
    }
    if report { println!("  O4 V1L 395 frames, {} distinct leaves, PT[0]={:#x}, {guards} guards, PT[296..512] clear",
        leaves.len(), pt[0]); }
    let ctx = xp(stack+4096, 512)?;
    if ctx[16] != BASE + 0x6000 || ctx[65..].iter().any(|&x| x != 0) {
        return Err("V1L scalar pointer or ctx tail".into());
    }
    let mut expected_scalar = [0u64; 512];
    for r in 0..32 {
        let ptr = if pages[r] != 0 { BASE + (8+9*r as u64)*4096 } else { 0 };
        let (pi,li) = if r < 16 { (r,17+r) } else { (33+r-16,49+r-16) };
        if ctx[pi] != ptr || ctx[li] != lens[r] as u64 { return Err(format!("V1L ctx region {r}")); }
        expected_scalar[34+r] = lens[r] as u64;
    }
    if typed.is_some()||app.is_some() {return Ok(());} // All typed scalar and data bytes checked by inspect_typed.
    if v.wide.is_some() {
        // Both comparisons succeed for 214 and 4096 in the specified
        // order. The two little-endian byte stores leave the high six zero.
        expected_scalar[0] = 214 + (214 << 8);
    } else if v.mixed {
        expected_scalar[34+9] = 0;
        expected_scalar[34+15] = 5;
        inspect_shortened(pool, "active", xp)?;
    } else if v.flagship {
        expected_scalar[0] = 1477; // scalar export and register 0
        expected_scalar[2] = 1477;
        expected_scalar[34+12] = 1477;
    }
    let scalar = xp(stack+8192, 512)?;
    if let Some(i) = (0..512).find(|&i| scalar[i] != expected_scalar[i]) {
        return Err(format!("V1L active scalar mismatch word {i}, want {} got {}", expected_scalar[i], scalar[i]));
    }
    if report && v.wide.is_some() {
        println!("  O9 M41 sealed {} bytes, scalar PA={:#x} read {:#x}, all 512 words match",
            WIDE_CODE.len(), stack+8192, scalar[0]);
    }
    let engine = v.flagship.then(engine_columns);
    let init: [[i64; 8]; 4] = [
        [16384, 65536, -65536, 131072, -131072, 196608, -1, 49152],
        [0, 0, 32768, 0, 65536, 65536, 32768, 0],
        [16384, 0, 16384, -8192, 12288, -4096, 9999, -131072],
        [-16384, 49152, -32768, 32768, -24576, 16384, -9999, 0],
    ];
    let mut visited = 0u32;
    for r in 0..32 {
        if v.mixed && rw & (1 << r) != 0 { continue; } // checked above including live prefix
        let addr = pt[8+9*r] & PA;
        for page in 0..pages[r] {
            let data = xp(addr + page as u64*4096, 512)?;
            for (i, &cell) in data.iter().enumerate() {
                let row = page * 512 + i;
                let expected = if let Some(phase) = v.wide {
                    wide_word(phase,wide_block(phase,r),row)
                } else if let Some(cols) = &engine { cols[r][row] }
                    else if row >= lens[r] { 0 }
                    else if v.mixed { (10000 * (r+1) + row) as u64 }
                    else if r < 4 { (init[r][row%8] + 16*(row/8) as i64) as u64 }
                    else { 0 };
                if cell != expected { return Err(format!("V1L data mismatch r={r} row={row}")); }
            }
        }
        if pages[r] > 0 { visited |= 1u32 << r; }
    }
    if v.wide.is_some() && visited != u32::MAX { return Err(format!("M52 missing region {visited:#x}")); }
    Ok(())
}

impl HostQemuObservation {
    pub fn verify_cache_fault(&self) -> Result<u64, String> {
        let v = self.v1.as_ref().ok_or("O7 missing QMP walk")?.as_ref().map_err(Clone::clone)?;
        let pa = v.v1l_pages;
        if !v.cache_fault || !self.shutdown_event_ok || !self.clean_exit
            || self.cr0 & (1 << 16) == 0 || self.cr2 != pa
            || self.ring0_pf_matching(3, Some(pa), None) != Some(pa) {
            return Err(format!("O7 WP, shutdown or supervisor #PF mismatch expected={pa:#x} CR2={:#x}", self.cr2));
        }
        Ok(pa)
    }

    pub fn verify_step10_v1l(&self, orbit: [u64; 3], opt: [u64; 2], k_hv: usize, checkpoint: &str)
        -> Result<(), String> {
        let v = self.v1.as_ref().ok_or("missing V1L QMP walk")?.as_ref().map_err(Clone::clone)?;
        let frozen = checkpoint == "opt";
        if v.active || (frozen || v.mixed || v.flagship) != v.v1l_active
            || v.mixed != (checkpoint == "mixed") || v.flagship != (checkpoint == "engine")
            || !self.clean_exit || !self.shutdown_event_ok {
            return Err("V1L freeze/shutdown mismatch".into());
        }
        let events: Vec<_> = self.exceptions.iter().filter(|e| e.cr3 == v.v1l).collect();
        let ce = expected_cache("CREATE_ENGINE",6)?;
        let fc = expected_cache("FASTCUT",6)?;
        let bad = expected_cache("HOSTILE",2)?;
        let prior = 56 + 2 + 2*k_hv + 8*(2+k_hv) + 2*(2+k_hv);
        let typed=if v.mixed {typed_images()?} else {Vec::new()};
        let app_warmups = k_hv * CASES.iter().enumerate().filter(|&(g,_)| g!=4&&g!=5).map(|(_,c)| c.chunks.len()).sum::<usize>();
        let expected = if frozen { 42 } else if v.flagship { prior+ce.len() } else {
            prior + ce.len()*(3+2*(k_hv+1)+1) + bad.len() + fc.len()*(12+k_hv+1)
                + 3 + typed.iter().map(Vec::len).sum::<usize>() + (1+k_hv)*CASES.iter().map(|c|c.chunks.len()).sum::<usize>() + app_warmups + 5 + usize::from(!v.mixed)
        };
        // The original V1L trace remains an exact prefix. Only normal boot
        // continues past it. Verify the extension before consuming that prefix.
        let events = if checkpoint == "normal" {
            let count = 3 * soldier_bytes::CHUNKS.len();
            if events.len() != expected + count + 1 {
                return Err(format!("V1L + soldiers + selfhost events {}, expected {expected}+{count}+1",events.len()));
            }
            let (prior,rest) = events.split_at(expected);
            let (tail,sort) = rest.split_at(count);
            let e=sort[0];
            if e.cpl!=3 || e.cs!=0x33 || e.rcx!=CTX || e.rsp!=RSP || e.vec!=6 || e.err!=0 ||
                e.cr2.is_some() || e.rdx!=0 || e.ip!=BASE+CASES[12].chunks[0].len() as u64-2 || e.rax!=4096 {
                return Err(format!("STEP14 sort TCG exit {e:x?}"));
            }
            selfhost(self.serial_diag.lines().find(|s|s.starts_with("STEP14_SELFHOST:")).ok_or("missing self-host")?)?;
            println!("  STEP14 sort TCG CPL=3 UD2 exits=1 scalar=4096");
            for (index,e) in tail.iter().enumerate() {
                let n = soldier_bytes::CHUNKS.len();
                let code = soldier_bytes::CHUNKS[index%n];
                let rows = soldier_bytes::TILES[index/n].0 as u64;
                if e.cpl != 3 || e.cs != 0x33 || e.rcx != CTX || e.rsp != RSP
                    || e.vec != 6 || e.err != 0 || e.cr2.is_some() || e.rdx != rows
                    || e.ip != BASE + code.len() as u64 - 2
                    || (index % n == n-1 && e.rax != soldier_bytes::TILES[index/n].1 as u64) {
                    return Err(format!("STEP12 TCG exit {index} rows={rows} {e:x?}"));
                }
            }
            println!("  STEP12 TCG exact CPL=3 UD2 exits={count} rows=4096/4096/1808 final RAX=3/3");
            prior
        } else { &events[..] };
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
            // Original four series, then a separate two-chunk OPT 8 phase series.
            for n in [8,512,1024,4096,8] {
                for _ in 0..2+k_hv {
                    for len in opt { clean(i, len, n)?; i += 1; }
                }
            }
            let mut beat = |chunks: &[Vec<u8>], rows: u64, export: Option<u64>| -> Result<(),String> {
                for chunk in chunks {
                    clean(i,chunk.len() as u64,rows)?;
                    i += 1;
                }
                if let Some(n) = export {
                    if events[i-1].rax != n {
                        return Err(format!("V1L flagship export at {} expected {n} got {}",i-1,events[i-1].rax));
                    }
                }
                Ok(())
            };
            // The first three reference beats exercise death and compaction.
            // Each sustained series then warms once before k_hv timed beats.
            for step in 1..=if v.flagship { 1 } else { 3 } {
                let draws = (0..4096).filter(|&j| j%16 < 12 && j/16%16 < 10 && j%13 > step+1).count();
                beat(&ce,4096,Some(draws as u64))?;
            }
            if !v.flagship {
                let live = (0..4096).filter(|&j| j%16 < 12 && j/16%16 < 10 && j%13 >= 3).count();
                for _ in 0..=k_hv { beat(&ce,4096,Some(live as u64))?; }
                for _ in 0..=k_hv { beat(&ce,4096,Some(4096))?; }
                beat(&ce,4096,Some(0))?;
                beat(&bad,6,None)?;
                for tick in 0..12i32 {
                    let active = (0..1024).filter(|&j| (0..4).contains(&(tick - j/64%8))).count();
                    beat(&fc,1024,Some(active as u64))?;
                }
                for tick in 0..=k_hv {
                    let active = (0..1024).filter(|&i| {
                        let start = if i < 960 { i/24 } else { i-920 };
                        (start..start+4).contains(&tick)
                    }).count();
                    beat(&fc,1024,Some(active as u64))?;
                }
                println!("  V1L TCG CreateEngine 3 reference + uniform/clustered/empty, hostile 2 slots, FastCut 12 reference + sustained. Exact RIP, RDX and all compact exports PASS");
                for _ in 0..3 {
                    clean(i,WIDE_CODE.len() as u64,4096)?;
                    if events[i].rax != 55 { return Err("V1L region 31 probe value".into()); }
                    i += 1;
                }
                println!("  V1L TCG 3 extended CTX probes r=31 RAX=55 exact UD2");
                for (g,group) in typed.iter().enumerate() {
                    for code in group {
                        clean(i,code.len() as u64,0)?;
                        i+=1;
                    }
                    println!("  O9 TCG typed group={g} CPL=3 exact UD2 exits={}",group.len());
                }
                if v.mixed {
                    let depth=self.serial_diag.lines().find_map(|line|line.strip_prefix("V1L_KSTACK_HWM: ")?.trim().parse::<u64>().ok())
                        .ok_or("missing typed stack measurement")?;
                    if depth==0 || depth>8600 {return Err(format!("typed stack high water {depth}"));}
                    let last = self.serial_diag.lines().find_map(|line|
                        line.strip_prefix("V1L_MIXED_HWM: ")?.trim().parse::<u64>().ok())
                        .ok_or("missing final mixed stack measurement")?;
                    if !(depth..=8600).contains(&last) {return Err(format!("mixed stack high water {last}"));}
                    println!("  O9 V1L_KSTACK_HWM: {last} (mixed freeze, typed={depth})");
                }
                if v.mixed && !self.serial_diag.contains("M38 typed grants U8 U32 I64 positive_case 3 expected_rejection 3 PASS") {
                    return Err("missing M38 guest controls".into());
                }
                if v.mixed {
                    for expected in ["R2 passes=2 fuel=3 post=100 Published PASS",
                        "R2 passes=3 fuel=3 post=100 Published PASS",
                        "R2 passes=4 fuel=3 post=101 Withheld(FuelExhausted) version=0->0 free=47->47 PASS"] {
                        if !self.serial_diag.lines().any(|s|s==expected) {return Err(format!("missing {expected}"));}
                        println!("  O9 guest receipt {expected}");
                    }
                }
                let mut app_exits = 0usize;
                for g in (0..CASES.len()).filter(|&g|g!=4&&g!=5) {
                    for iter in 0..=k_hv {
                        if iter > 0 {
                            for code in CASES[g].chunks {clean(i,code.len() as u64,0)?;i+=1;app_exits+=1;}
                        }
                        for c in &CASES[g..g+if g==3{3}else{1}] {
                            for code in c.chunks {clean(i,code.len() as u64,0)?;i+=1;app_exits+=1;}
                        }
                    }
                }
                println!("  O9 applications exact CPL=3 UD2 exits={app_exits}");
                if v.mixed {
                    for expected in ["M50 Withheld(FuelExhausted) version=0->0 free=45->45 PASS",
                        "FastCut expected_revision withheld version=2->2 free=37->37 PASS",
                        "M51 FastCut pinned across playback ingress withhold edit PASS"] {
                        if !self.serial_diag.lines().any(|s|s==expected){return Err(format!("missing {expected}"));}
                        println!("  O9 guest receipt {expected}");
                    }
                    for s in self.serial_diag.lines().filter(|s|s.starts_with("V1L_APP")) {println!("  O9 {s}");}
                }
                // W9 write and sum, fuel, last-output overflow and mixed lengths.
                // Check actual Ring-3 RAX at each UD2 as well as RIP, context and RDX.
                for (len, rows, expected_rax) in [(29,8,32),(32,8,528),(21,8,1),(27,8,9),(81,0,5)] {
                    clean(i, len, rows)?;
                    if events[i].rax != expected_rax {
                        return Err(format!("V1L probe #{i} RAX expected {expected_rax}, got {}", events[i].rax));
                    }
                    i += 1;
                }
                println!("  V1L TCG probe RAX=32/528/1/9/5 and five exact UD2 exits");
                if !v.mixed {
                    clean(i, 74, 5)?;
                    if events[i].rax != 275 { return Err(format!("Beat 2 sum expected 275, got {}", events[i].rax)); }
                    i += 1;
                    println!("  V1L Beat 2 RO RDX=5 RAX=275 exact UD2");
                }
            }
        }
        if i != events.len() { return Err(format!("unconsumed V1L events after {i}")); }
        println!("  V1L host CR3={:#x} pages={:#x} exact events={i} active={} mixed={} flagship={}",
            v.v1l, v.v1l_pages, v.v1l_active, v.mixed, v.flagship);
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
        let mut rax = None;
        let mut rcx = None;
        let mut rdx = None;
        let mut rsp = None;
        let mut cr3 = None;
        // Stop at the next header even if the current dump is truncated.
        while let Some(row) = lines.next_if(|row| !row.contains(" v=")) {
            if row.starts_with("RAX=") {
                rax = parse_hex_after(row, "RAX=");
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
            rax: rax.ok_or_else(missing)?, rcx: rcx.ok_or_else(missing)?, rdx: rdx.ok_or_else(missing)?,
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
    if (e.vec, e.err, e.cpl, e.cs, e.ip, e.rax, e.rcx, e.rdx, e.rsp, e.cr2, e.cr3)
        != (14, 4, 3, 0x33, BASE+11, 0, BASE+0x6000, CTX, RSP, Some(BASE+0x6000), 0xdd95000)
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
    run_observer(lock,out_dir,esp_subdir,log_stem,timeout,None,None)
}

#[derive(Clone, Copy)]
pub(crate) enum ConsoleMode { Standard, Wide }

impl ConsoleMode {
    pub(crate) fn size(self) -> (usize, usize) {
        match self {
            Self::Standard => (1280, 800),
            Self::Wide => (1920, 1200),
        }
    }
}

pub(crate) fn run_console(lock:&ToolLock,out_dir:&Path,esp:&str,stem:&str,mode:ConsoleMode)->Result<(),String> {
    run_observer(lock,out_dir,esp,stem,Duration::from_secs(70),Some(mode),None).map(|_|())
}

fn run_observer(lock:&ToolLock, out_dir:&Path, esp_subdir:&str, log_stem:&str,
    timeout:Duration, console:Option<ConsoleMode>, blang:Option<(&Answers,BlangMode)>)->Result<HostQemuObservation,String> {
    let esp_dir = out_dir.join(esp_subdir);
    let serial_log = out_dir.join(format!("{log_stem}.log"));
    let int_log = out_dir.join(format!("{log_stem}.int.log"));
    let _ = fs::remove_file(&serial_log);
    let _ = fs::remove_file(&int_log);

    let port = allocate_ephemeral_port()?;
    let qmp_arg = format!("tcp:127.0.0.1:{port},server=on,wait=off");

    // COM2 carries only a checkpoint number. QMP supplies all observations.
    let mut command = Command::new(&lock.qemu_exe()?.path);
    let rendezvous = if esp_subdir == "esp-v1l-mixed" { Some(allocate_ephemeral_port()?) } else { None };
    command.args([
            "-machine", "q35,kernel-irqchip=split",
            "-device", if esp_subdir.starts_with("esp-nvme-") { "intel-iommu,aw-bits=48" } else {"intel-iommu"},
            "-cpu", if esp_subdir.starts_with("esp-nvme-") && esp_subdir!="esp-nvme-high" {"max,phys-bits=36"} else {"max"},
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
        ]);
    if let Some(ConsoleMode::Wide) = console {
        command.args(["-vga", "none", "-device", "VGA,edid=on,xres=1920,yres=1200"]);
    }
    if let Some(port) = rendezvous {
        command.args(["-serial",&format!("tcp:127.0.0.1:{port},server=on,wait=off")]);
    }
    command.stderr(Stdio::null());
    let fixture=nvme_oracle::Fixture::prepare(out_dir,esp_subdir,&mut command)?;
    let mut storage_verdict: Result<(),String>=Ok(());
    let mut child = command.stdin(Stdio::null())
        .stdout(Stdio::null())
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

    let mut obs = HostQemuObservation {
        shutdown_event_ok: false,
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
        tpm2_mmio_uc_ok: false,
        exceptions: Vec::new(),
        v1: None,
        serial_diag: String::new(),
    };

    if let Some(port) = rendezvous {
        let walk = (|| -> Result<(),String> {
            use std::io::Read;
            let mut wire = TcpStream::connect_timeout(
                &format!("127.0.0.1:{port}").parse().unwrap(), Duration::from_secs(3))
                .map_err(|e| format!("O9 COM2 connection: {e}"))?;
            wire.set_read_timeout(Some(timeout)).map_err(|e| e.to_string())?;
            let map = out_dir.join(format!("kernel-{esp_subdir}.map"));
            let mut base = None;
            let mut inspected = 0;
            for phase in 0..68 {
                // OVMF also emits console escapes on COM2 before the kernel starts.
                let mut tag = [0u8;4];
                for _ in 0..65536 {
                    if start.elapsed() >= timeout { return Err("O9 checkpoint timeout".into()); }
                    tag.rotate_left(1);
                    wire.read_exact(&mut tag[3..]).map_err(|e| format!("O9 checkpoint {phase}: {e}"))?;
                    if tag[..3] == *b"V1L" && tag[3] >= 0xa0 { break; }
                    if phase != 0 && tag[0] != 0 { break; }
                }
                if tag != [0x56,0x31,0x4c,0xa0+phase] { return Err(format!("O9 wrong checkpoint {tag:?}")); }
                qmp_hmp(&mut writer,&mut reader,"stop")?;
                let status = qmp_hmp(&mut writer,&mut reader,"info status")?;
                if !status.contains("paused") { return Err(format!("O9 freeze failed {status}")); }
                let regs = qmp_hmp(&mut writer,&mut reader,"info registers")?;
                obs.cr3 = parse_hex_after(&regs,"CR3=").ok_or("O9 missing CR3")?;
                obs.gdt_base = parse_desc_table(&regs,"GDT=").ok_or("O9 missing GDT")?.0;
                obs.idt_base = parse_desc_table(&regs,"IDT=").ok_or("O9 missing IDT")?.0;
                let v = inspect_v1_tables(&obs,&map,"unified",Some(phase),&mut writer,&mut reader)?;
                if base.replace(v.v1l_pages).is_some_and(|old| old != v.v1l_pages) {
                    return Err("O9 pool moved".into());
                }
                qmp_hmp(&mut writer,&mut reader,"cont")?;
                wire.write_all(&[0x50+phase]).map_err(|e| e.to_string())?;
                inspected += 1;
            }
            println!("  O9 esp-v1l-mixed checkpoints={inspected}");
            Ok(())
        })();
        if let Err(e) = walk {
            let _ = child.kill();
            let _ = child.wait();
            return Err(format!("{e}\n{}",fs::read_to_string(&serial_log).unwrap_or_default()));
        }
    }

    // The final freeze must supply fresh registers of its own.
    obs.cr3 = 0;
    obs.gdt_base = 0;
    obs.idt_base = 0;

    let mut sent=0;
    if let Some(mode) = console {
        let path=out_dir.join(format!("{log_stem}.ppm"));
        let mut device=ConsoleProbe{mode,tx:&mut writer,rx:&mut reader,log:&serial_log,sent:0,cursor:0};
        let result=match blang {
            Some((answers,which))=>device.exercise14(&path,answers,which),
            None=>device.exercise(&path),
        };
        match result {
            Ok(n)=>sent=n,
            Err(e)=>{
                let _=child.kill();
                let _=child.wait();
                return Err(e);
            }
        }
    }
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
    obs.shutdown_event_ok = shutdown_event_ok;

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
        if esp_subdir == "esp-prod" && obs.cr3 != 0 {
            // Independently walk active Kernel CR3 via QMP `xp` to verify all 5 TCG TPM 2.0
            // CRB locality pages (0xFED4_0000..0xFED4_5000) are mapped 4 KiB identity UC (XD|RW|PCD|PWT|P).
            let mut all_uc = true;
            for loc in 0u64..5 {
                let va = 0xFED4_0000u64 + loc * 4096;
                let mut table = obs.cr3 & PA;
                let mut walk_ok = true;
                for shift in [39u64, 30, 21] {
                    let cmd = format!("xp /1gx 0x{:x}", table + ((va >> shift) & 511) * 8);
                    let entry = qmp_hmp(&mut writer, &mut reader, &cmd)
                        .ok()
                        .and_then(|s| parse_xp_values(&s).into_iter().next())
                        .unwrap_or(0);
                    if (entry & 1) == 0 || (entry & (1 << 7)) != 0 || (entry & PA) == 0 {
                        walk_ok = false;
                        break;
                    }
                    table = entry & PA;
                }
                if !walk_ok {
                    all_uc = false;
                    break;
                }
                let cmd = format!("xp /1gx 0x{:x}", table + ((va >> 12) & 511) * 8);
                let leaf = qmp_hmp(&mut writer, &mut reader, &cmd)
                    .ok()
                    .and_then(|s| parse_xp_values(&s).into_iter().next())
                    .unwrap_or(0);
                // Required: P(1) | RW(2) | PWT(8) | PCD(16) | XD(1<<63), !US(4), !PS(128), !G(256), PA == va.
                if (leaf & !0x60) != (va | XD | 0x1B) {
                    all_uc = false;
                    break;
                }
            }
            obs.tpm2_mmio_uc_ok = all_uc;
        }
        if matches!(esp_subdir, "esp" | "esp-v1-active" | "esp-v1l-active" | "esp-v1l-mixed" | "esp-v1l-flagship" | "esp-v1l-cache-fault") {
            let map = out_dir.join(format!("kernel-{esp_subdir}.map"));
            obs.v1 = Some(inspect_v1_tables(&obs, &map, esp_subdir, None, &mut writer, &mut reader));
        }
        if let Some(f)=&fixture {
            storage_verdict=f.frozen(&obs,&mut writer,&mut reader);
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
    if let Some(f)=fixture {
        storage_verdict.and_then(|_|f.finish(&obs,&int_txt))
            .map_err(|e|format!("{esp_subdir}: {e}\n{}",obs.serial_diag))?;
    } else {
        if !obs.vtd_root_all_zero {return Err(format!("{esp_subdir} missing deny-all root"));}
        println!("  [QMP] {esp_subdir} vtd_root_all_zero=true");
    }
    if let Some((_,which))=blang {finish14(&obs,sent,which)?;}
    else if console.is_some() { finish_console(&obs,sent)?; }
    Ok(obs)
}


#[path = "typed_reference.rs"]
mod reference;

pub(crate) fn typed_images() -> Result<Vec<Vec<Vec<u8>>>,String> {
    let mut groups:Vec<Vec<Vec<u8>>>=Vec::new();
    for line in include_str!("../../kernel/core/src/beat_v1l/typed_bytes.rs").lines() {
        let s=line.trim();
        if s=="&[" {groups.push(Vec::new());}
        else if let Some(bytes)=s.strip_prefix("&[").and_then(|s|s.strip_suffix("],")) {
            let b=bytes.split(',').map(|x|x.trim().parse::<u8>())
                .collect::<Result<Vec<_>,_>>().map_err(|e|e.to_string())?;
            groups.last_mut().ok_or("missing typed group")?.push(b);
        }
    }
    if groups.len()!=21 || groups.iter().enumerate().any(|(i,v)|v.len()!=if i<3 {6} else if i<10 {8} else {1}) {
        return Err("typed image count".into());
    }
    Ok(groups)
}

fn typed_phase(p:u8) -> (usize,u8) {
    if p<17 {((p as usize-5)/4,(p-5)%4)} else if p<32 {((p-14) as usize,2)}
    else {(18+((p-32)/2) as usize,2+p%2)}
}

fn reference_check(bytes:&[u8],expected:&[u8],used:usize) -> Result<(),String> {
    if bytes.len()!=expected.len() || used>bytes.len() {return Err("O9 byte count".into());}
    if let Some(i)=(0..bytes.len()).find(|&i|bytes[i]!=expected[i]) {
        return Err(format!("O9 {} byte={i} expected={} actual={}",if i<used {"prefix"} else {"C1"},expected[i],bytes[i]));
    }
    Ok(())
}

// In the mixed image checkpoints 5..37 extend the original five stops.
// Read guest RAM independently even while the user page tables are detached.
fn inspect_typed(v:&V1Tables,phase:u8,xp:&mut impl FnMut(u64,usize)->Result<Vec<u64>,String>)
    -> Result<(),String>
{
    let (g,step)=typed_phase(phase);
    let base=v.v1l_pages;
    let pool=base+11*4096;
    let mut checked=0;
    let mut tail=0;
    let stage=["dirty ingress","ingress","Ring 3","collect"][step as usize];
    for r in 0..32 {
        let Some((w,n))=reference::layout(g,r) else {continue;};
        if step<2 && r>=3 || step==3 && r<16 {continue;}
        let mut data=Vec::new();
        for pg in 0..(w*n).div_ceil(4096).max(1) {
            data.extend(xp(pool+r as u64*32768+pg as u64*4096,512)?.into_iter().flat_map(u64::to_le_bytes));
        }
        let expected=if step==0 {vec![0xaa;4096]} else {reference::page(g,r,step==3)};
        let used=if g>=10 {w*reference::rows(g)} else if step==3 {w*reference::SHORT[g][r-16]} else {w*n};
        reference_check(&data,&expected,used).map_err(|e|format!("{e} {stage} group={g} r={r}"))?;
        if step==1 || step==3 {
            tail+=data.len()-used;
            if used%8!=0 {
                let mut negative_case=data.clone();
                negative_case[used..used.next_multiple_of(8)].fill(0xaa);
                if !matches!(reference_check(&negative_case,&expected,used),Err(ref e) if e.starts_with("O9 C1")) {
                    return Err("M48 expected_rejection missing".into());
                }
            }
        }
        checked+=data.len();
    }
    if step==2 && xp(base+10*4096,512)?!=reference::scalar(g) {
        return Err(format!("O9 group={g} scalar RAM mismatch"));
    }
    if g>=10 {
        let s=reference::ctrl_scalar(g);
        println!("  O9 {} group={g} n={} {stage} scalar={} flag={} page_bytes={checked} tail={tail} PASS",
            if g<=12 {"R2"} else {"So3"},reference::rows(g),s[0],s[1]);
    }
    println!("  O9 typed group={g} {stage} bytes={checked} C1={tail} reference_check PASS");
    Ok(())
}

#[path="../../kernel/core/src/beat_v1l/app_data.rs"]
mod app_data;
#[path="../../kernel/core/src/beat_v1l/soldier_bytes.rs"]
mod soldier_bytes;

pub fn check_soldier_table(root: &Path, path: &Path) -> Result<(), String> {
    let table = fs::read_to_string(path).map_err(|e| e.to_string())?;
    let source = fs::read_to_string(root.join("kernel/core/src/beat_v1l/soldier_bytes.rs"))
        .map_err(|e| e.to_string())?;
    if table != source.replace("\r\n", "\n")
        || table != include_str!("../../kernel/core/src/beat_v1l/soldier_bytes.rs").replace("\r\n", "\n")
        || !(1..=8).contains(&soldier_bytes::CHUNKS.len())
        || soldier_bytes::CHUNKS
            .iter()
            .any(|code| !(2..=4096).contains(&code.len()))
    {
        return Err("soldier guest/host table differs from live blockc".into());
    }
    let ram = fs::read(path.with_extension("ram")).map_err(|e| e.to_string())?;
    let mut rest = ram.as_slice();
    for ((n, scalar, sha), rows) in soldier_bytes::TILES.into_iter().zip([4096, 4096, 1808, 512]) {
        if n != rows || rest.len() < n * 96 {
            return Err("soldier tile length".into());
        }
        let (bytes, next) = rest.split_at(n * 96);
        let expected: Vec<_> = sha.into_iter().flat_map(u32::to_be_bytes).collect();
        let xor = bytes[24 * n..32 * n]
            .chunks_exact(8)
            .fold(0i64, |a, b| a ^ i64::from_le_bytes(b.try_into().unwrap()));
        if crate::sha256::sha256_bytes(bytes).as_slice() != expected || xor != scalar {
            return Err("soldier reference SHA-256 or XOR mismatch".into());
        }
        rest = next;
    }
    if !rest.is_empty() {
        return Err("unused bytes in soldier reference".into());
    }
    println!("PASS C13 regenerated code, 3 tiles + smoke, independent SHA-256 and XOR");
    Ok(())
}

pub fn check_soldier_serial(log: &str) -> Result<(), String> {
    let pool = log
        .lines()
        .find(|s| {
            s.starts_with("HUGE_POOL: OK base=")
                && s.contains(" size_mib=32 staging=4 protected=11 zero_us=")
                && s.ends_with(" queue=1 splits=0")
        })
        .ok_or("missing huge carve")?;
    println!("{pool}");
    let mut lines = log.lines().filter(|s| s.starts_with("STEP12_TILE:"));
    for (i, (n, scalar, sha)) in soldier_bytes::TILES[..3].iter().enumerate() {
        let line = lines.next().ok_or("missing STEP12 tile")?;
        let prefix = ((sha[0] as u64) << 32) | sha[1] as u64;
        if !line.starts_with(&format!(
            "STEP12_TILE: PASS tile={i} rows={n} scalar={scalar} sha256_prefix={prefix:#x} "
        )) || !line.ends_with(" ref_match=1")
        {
            return Err(format!("bad STEP12 receipt {line}"));
        }
        println!("{line}");
    }
    let line = log
        .lines()
        .find(|s| s.starts_with("STEP12_SOLDIERS: PASS rows_mode=full_10000 rows=10000 tiles=3 "))
        .ok_or("missing STEP12 soldiers")?;
    let value = |k: &str| {
        line.split_whitespace()
            .find_map(|f| f.strip_prefix(k)?.parse::<u64>().ok())
    };
    if lines.next().is_some()
        || !line.contains(" out_bytes=960000 ref_match=1 ")
        || !matches!(value("STEP12_KSTACK_HWM="), Some(1..=8600))
        || value("compute_us=")
            .ok_or("compute")?
            .checked_add(value("overhead_us=").ok_or("overhead")?)
            != Some(value("total_us=").ok_or("total")?)
    {
        return Err(format!("STEP12 totals or stack {line}"));
    }
    println!("{line}");
    Ok(())
}

#[path="../../kernel/core/src/beat_v1l/app_bytes.rs"]
mod app_bytes;
use app_bytes::CASES;
pub const APP_TABLE:&str=include_str!("../../kernel/core/src/beat_v1l/app_bytes.rs");
static REFERENCE:std::sync::OnceLock<Vec<u8>>=std::sync::OnceLock::new();
fn app_bytes(g:usize,r:usize)->usize{
    let c=&CASES[g];let w=c.widths[r] as usize;
    if w==0 {0}else{(c.lens[r] as usize*w).div_ceil(4096).max(1)*4096}
}
fn offset(g:usize)->usize{
    (0..g).map(|j|4096+(0..32).map(|r|app_bytes(j,r)).sum::<usize>()).sum()
}
pub fn load_apps(path:&Path)->Result<(),String>{
    let bytes=fs::read(path).map_err(|e|e.to_string())?;
    if CASES.len()!=15 || bytes.len()!=offset(15){return Err("V3 RAM extent".into());}
    for (g,c) in CASES.iter().enumerate(){
        let p=offset(g);
        if bytes[p..p+8]!=c.scalar.to_le_bytes()||bytes[p+8]!=c.fuel as u8||c.outputs+c.carry.len()>16{
            return Err(format!("V3 host handoff {}",c.name));
        }
    }
    println!("PASS V3 regenerated guest and host tables identical, {} bytes reference",bytes.len());
    REFERENCE.set(bytes).map_err(|_|"duplicate V3 handoff".into())
}
fn app_frame(g:usize,r:usize)->u64{
    if (4..=5).contains(&g) {
        if r==0{return 19;}
        if r>=16{return (r+8) as u64;}
        if g==5&&r>=6{return (r+4) as u64;}
    }
    r as u64
}
fn inspect_app(v:&V1Tables,phase:u8,xp:&mut impl FnMut(u64,usize)->Result<Vec<u64>,String>)->Result<(),String>{
    let g=((phase-38)/2) as usize;
    let c=&CASES[g];let after=phase%2!=0;
    let pool=v.v1l_pages+11*4096;
    let bytes=REFERENCE.get().ok_or("no RAM reference")?;
    let mut pos=offset(g);
    if !after {
        let actual:Vec<_>=xp(pool-4096,512)?.into_iter().flat_map(u64::to_le_bytes).collect();
        if actual!=bytes[pos..pos+4096]{return Err(format!("V3 scalar page {}",c.name));}
    }
    pos+=4096;
    let mut checked=0;let mut h=14695981039346656037u64;
    for r in 0..32{
        let n=app_bytes(g,r);
        if n==0{continue;}
        let pa=pool+32768*app_frame(g,r);
        let mut actual=Vec::with_capacity(n);
        for i in (0..n).step_by(4096){actual.extend(xp(pa+i as u64,512)?.into_iter().flat_map(u64::to_le_bytes));}
        let mut expected=bytes[pos..pos+n].to_vec();pos+=n;
        let w=c.widths[r] as usize;let used=w*c.active[r] as usize;
        if (16..16+c.outputs).contains(&r){
            if after && !c.fuel && g!=4 {expected[used..].fill(0);}
            for x in actual[..used].chunks_exact(w){
                let mut word=[0;8];word[..w].copy_from_slice(x);
                h=(h^u64::from_le_bytes(word)).wrapping_mul(1099511628211);
            }
        }
        if let Some(i)=actual.iter().zip(&expected).position(|(a,b)|a!=b){
            return Err(format!("O9 {} after={after} r{r} byte={i} expected={} got={}",c.name,expected[i],actual[i]));
        }
        if (3..=5).contains(&g)&&(1..6).contains(&r){
            let first=offset(3)+4096+(0..r).map(|k|app_bytes(3,k)).sum::<usize>();
            if pa!=pool+32768*r as u64||bytes[first..first+n]!=actual{return Err("O9 reader carry".into());}
            println!("  O9 {} after={after} static r{r} PA={pa:#x} SHA256={}",c.name,crate::sha256::to_hex(&crate::sha256::sha256_bytes(&actual)));
        }
        checked+=n;
    }
    if (3..=5).contains(&g) {
        let first=offset(3)+4096;
        let tick:Vec<_>=xp(pool,512)?.into_iter().flat_map(u64::to_le_bytes).collect();
        if tick!=bytes[first..first+4096]{return Err("O9 pinned tick".into());}
    }
    if h!=c.digest||pos!=offset(g+1){return Err("O9 reference digest".into());}
    println!("  O9 app={} after={after} mapped={} page_bytes={checked} scalar={} fuel={} digest={h:016x} PASS",c.name,c.ro+c.rw,c.scalar,c.fuel);
    Ok(())
}

// Oracle 13. The script shares the existing Q35 image, QMP transport and
// shutdown observer. Only the host builds expected rows and reads the GOP.
#[path = "../../kernel/core/src/console_font.rs"]
mod console_font;

fn number(line: &str, name: &str) -> Result<u64, String> {
    let mut values = line
        .split_ascii_whitespace()
        .filter_map(|w| w.strip_prefix(name).and_then(|v| v.strip_prefix('=')));
    let value = values.next().ok_or_else(|| format!("missing {name}: {line}"))?;
    if values.next().is_some() {
        return Err(format!("duplicate {name}"));
    }
    value.parse().map_err(|_| format!("bad {name}: {value}"))
}
fn console_hwm(line: &str) -> Result<u64, String> {
    let h = number(line, "STEP13_KSTACK_HWM")?;
    if !(1..=8600).contains(&h) {
        return Err(format!("STEP13_KSTACK_HWM={h} out of budget"));
    }
    Ok(h)
}
pub(crate) fn check_console_control() -> Result<(), String> {
    let p = "CONSOLE_REBOOT_CLEAN restore=ok keys=71 ring_dropped=0";
    if console_hwm(&format!("{p} STEP13_KSTACK_HWM=8600")) != Ok(8600)
        || console_hwm(&format!("{p} STEP13_KSTACK_HWM=8601")).is_ok()
        || console_hwm(p).is_ok()
    {
        return Err("N12 stack negative control failed".into());
    }
    println!("PASS [N12] 8600 accepted, 8601 and missing STEP13_KSTACK_HWM rejected");
    Ok(())
}

fn s2l_host(c: u8) -> u32 {
    let x = c as f64 / 255.0;
    let lin = if x <= 0.04045 {
        x / 12.92
    } else {
        ((x + 0.055) / 1.055).powf(2.4)
    };
    (lin * 65535.0).round() as u32
}

fn l2s_host(q: u32) -> u8 {
    let y = q as f64 / 4095.0;
    let s = if y <= 0.0031308 {
        12.92 * y
    } else {
        1.055 * y.powf(1.0 / 2.4) - 0.055
    };
    (s * 255.0).round().clamp(0.0, 255.0) as u8
}

fn blend_ch_host(bg: u8, fg: u8, cov: u8) -> u8 {
    let b = s2l_host(bg);
    let f = s2l_host(fg);
    let a = cov as u32;
    let lin = (b * (255 - a) + f * a + 127) / 255;
    let q = if lin >= 65528 { 4095 } else { (lin + 8) >> 4 };
    l2s_host(q)
}

fn dark_cov_host(cov: u8) -> u8 {
    let c = cov as u32;
    ((c * (105 + (150 * c) / 255)) / 255) as u8
}

fn blend_rgb_host(bg: u32, fg: u32, cov: u8) -> u32 {
    let c = dark_cov_host(cov);
    let r = blend_ch_host(((bg >> 16) & 255) as u8, ((fg >> 16) & 255) as u8, c) as u32;
    let g = blend_ch_host(((bg >> 8) & 255) as u8, ((fg >> 8) & 255) as u8, c) as u32;
    let b = blend_ch_host((bg & 255) as u8, (fg & 255) as u8, c) as u32;
    (r << 16) | (g << 8) | b
}

fn cfnt_glyph(b: u8) -> &'static [u8] {
    let idx = if (32..=126).contains(&b) { (b - 32) as usize } else { (b'?' - 32) as usize };
    let stride = console_font::CELL_W * console_font::CELL_H;
    &console_font::CFNT_12X26_PAYLOAD[idx * stride..(idx + 1) * stride]
}

fn draw_expected(pixels: &mut [u32], width: usize, col: usize, top: usize, b: u8, bg: u32, ink: u32) {
    let g = cfnt_glyph(b);
    let cw = console_font::CELL_W;
    let ch = console_font::CELL_H;
    for y in 0..ch {
        for x in 0..cw {
            pixels[(top + y) * width + col * cw + x] = blend_rgb_host(bg, ink, g[y * cw + x]);
        }
    }
}

struct ConsoleProbe<'a> {
    mode: ConsoleMode,
    tx: &'a mut TcpStream,
    rx: &'a mut BufReader<TcpStream>,
    log: &'a Path,
    sent: u64,
    cursor: usize,
}

impl ConsoleProbe<'_> {
    fn hmp(&mut self, s: &str) -> Result<String, String> {
        qmp_hmp(self.tx, self.rx, s)
    }
    fn action(&mut self, s: &str) -> Result<(), String> {
        let response = self.hmp(s)?;
        if !response.trim().is_empty() {
            return Err(format!("HMP {s}: {response}"));
        }
        Ok(())
    }
    fn wait(&mut self, tag: &str, limit: u64) -> Result<String, String> {
        let t = Instant::now();
        while t.elapsed() < Duration::from_secs(limit) {
            let raw = fs::read(self.log).unwrap_or_default();
            let tail = raw.get(self.cursor..).ok_or("console log truncated")?;
            let Some(eol) = tail.iter().rposition(|&b| b == b'\n') else {
                thread::sleep(Duration::from_millis(10));
                continue;
            };
            let text = String::from_utf8_lossy(&tail[..=eol]);
            for l in text.split_inclusive('\n') {
                self.cursor += l.len();
                if l.contains("FATAL") || l.contains("PANIC") {
                    return Err(l.into());
                }
                if l.starts_with("COMMAND_UNKNOWN") {
                    return Err(format!("input receipt: unknown command before {tag}"));
                }
                if l.starts_with(tag) {
                    return Ok(l.trim_end().to_string());
                }
            }
            thread::sleep(Duration::from_millis(10));
        }
        Err(format!("console missing {tag}"))
    }
    fn key(&mut self, q: &str) -> Result<(), String> {
        self.action(&format!("sendkey {q} 40"))?;
        self.sent += 1;
        thread::sleep(Duration::from_millis(120));
        Ok(())
    }
    fn command(&mut self, s: &str) -> Result<(), String> {
        for b in s.bytes() {
            if b == b' ' {
                self.key("spc")?;
            } else {
                self.key(&(b as char).to_string())?;
            }
        }
        self.key("ret")
    }
    fn pixels(&mut self, n: usize, soldiers: &[String]) -> Result<(), String> {
        let sha = crate::sha256::sha256_bytes(&console_font::CFNT_12X26_PAYLOAD);
        for i in 0..8 {
            let expected_w = u32::from_be_bytes([sha[4 * i], sha[4 * i + 1], sha[4 * i + 2], sha[4 * i + 3]]);
            let hdr_w = u32::from_le_bytes([
                console_font::CFNT_12X26_HEADER[32 + 4 * i],
                console_font::CFNT_12X26_HEADER[33 + 4 * i],
                console_font::CFNT_12X26_HEADER[34 + 4 * i],
                console_font::CFNT_12X26_HEADER[35 + 4 * i],
            ]);
            if expected_w != hdr_w {
                return Err("CFNT1 header payload SHA-256 mismatch".into());
            }
        }
        let hud_h = console_font::HUD_H;
        let (width, height) = self.mode.size();
        let rows = (height - hud_h) / console_font::CELL_H;
        let skip = soldiers.len() * 2;
        let mut actual = Vec::with_capacity(width * height);
        for i in (0..width * height).step_by(8192) {
            let base = 0x80000000usize + i * 4;
            let count = (width * height - i).min(8192) / 2;
            let words = parse_xp_values(&self.hmp(&format!("xp /{count}gx {base:#x}"))?);
            if words.len() != count {
                return Err("incomplete console xp read".into());
            }
            for pair in words {
                actual.push(pair as u32);
                actual.push((pair >> 32) as u32);
            }
        }

        // Construct the grid directly from the commands and serial timings.
        // The host uses no guest ring, row map, dirty state or layout code.
        // Pre-2021 calm neutral console: #181818 ground + blank 40px top margin.
        let mut expected = vec![0x181818u32; width * height];
        let first_prompt = rows - 1 - skip;
        for r in 0..rows {
            let top = 40 + r * 26;
            let mut text = |col: usize, s: &str, ink: u32| {
                for (j, b) in s.bytes().enumerate() {
                    draw_expected(&mut expected, width, col + j, top, b, 0x181818, ink);
                }
            };
            if r < first_prompt {
                text(2, &format!("row {} / {n}", n - first_prompt + r), 0x7a7872);
                text(20, "|", 0x7a7872);
                text(24, "scroll", 0x8f8d86);
            } else if (r - first_prompt) % 2 == 1 {
                text(2, &soldiers[(r - first_prompt) / 2], 0xc9a255);
            } else {
                text(2, "createos$ ", 0x8f8d86);
                if r == first_prompt {
                    text(width / 12 - 22, &format!("SCROLL  {n} ROWS"), 0x7a7872);
                }
                if r == rows - 1 {
                    for y in top..top + 26 {
                        expected[y * width + 144..y * width + 156].fill(0xcccac2);
                    }
                } else {
                    text(12, "soldiers", 0xcccac2);
                }
            }
        }
        for (k, (&got, &pixel)) in actual.iter().zip(&expected).enumerate() {
            if got != pixel {
                return Err(format!("console pixel mismatch scroll={n} skip={skip} x={} y={} actual={got:#x} expected={pixel:#x}", k%width, k/width));
            }
        }
        println!("  PASS [QMP xp] scroll={n} skip={skip} pixels={} independent glyph comparison (calm neutral console)", expected.len());
        Ok(())
    }
    fn idle_mappings(&mut self) -> Result<(), String> {
        // As in the existing host oracle, ask QEMU to translate in the
        // active guest context. Check a known present address as a control.
        self.action("stop")?;
        let regs = self.hmp("info registers")?;
        let cr3 = parse_hex_after(&regs, "CR3=")
            .filter(|v| *v != 0)
            .ok_or("idle CR3")?;
        let fb = self.hmp("gva2gpa 0x80000000")?;
        if parse_hex_after(&fb, "0x") != Some(0x80000000) {
            return Err(format!("N17 GOP control {fb}"));
        }
        for (name, address) in [
            ("IOAPIC", 0xfec00000u64),
            ("ECAM", 0xe0000000),
            ("DMAR", 0xfed90000),
        ] {
            if !self.hmp(&format!("gva2gpa {address:#x}"))?.contains("Unmapped") {
                return Err(format!("N17 {name} mapped at prompt"));
            }
        }
        println!("  PASS [N17] idle CR3={cr3:#x} GOP present IOAPIC ECAM DMAR unmapped");
        self.action("cont")
    }

    fn exercise(&mut self, shot: &Path) -> Result<u64, String> {
        self.wait("STEP12_SOLDIERS: PASS", 25)?;
        let start = Instant::now();
        loop {
            self.action("sendkey shift 40")?;
            thread::sleep(Duration::from_millis(250));
            if fs::read_to_string(self.log)
                .unwrap_or_default()
                .contains("STEP13_CONSOLE_INTERACTIVE")
            {
                break;
            }
            if start.elapsed() > Duration::from_secs(5) {
                return Err("console failed to arm".into());
            }
        }
        let (width, height) = self.mode.size();
        let (cols, rows) = (width / 12, (height - 40) / 26);
        let ready = self.wait(&format!("STEP13_CONSOLE_READY kbd=polled mode=ready ccb_irq1=0 ccb_irq12=0 aux_dis=1 xlat=1 cols={cols} rows={rows} pitch={width} fmt=1 "), 2)?;
        println!("  {ready}");
        self.wait("STEP13_CONSOLE_INTERACTIVE", 2)?;
        self.command("info")?;
        let info = self.wait("INFO mode=ready ", 3)?;
        if number(&info, "hugepool_free_before")? != 11 || number(&info, "hugepool_free_after")? != 9
            || number(&info, "cols")? != cols as u64 || number(&info, "rows")? != rows as u64
        {
            return Err(format!("pool accounting {info}"));
        }
        let releases = number(&info, "released")?;
        let keys = number(&info, "key_makes")?;
        if releases != 4 || keys != self.sent {
            return Err(format!(
                "input receipt: info keys={keys}/{} released={releases}/4",
                self.sent
            ));
        }
        self.wait("STEP13_PROMPT", 2)?;
        let turn = format!("scroll {rows}");
        for (cmd, n) in [("scroll", 200), (turn.as_str(), rows as u64)] {
            self.command(cmd)?;
            let line = self.wait("SCROLL ", 3)?;
            if number(&line, "n")? != n || number(&line, "presents")? != 1 || number(&line, "copies")? != 0
            {
                return Err(format!("bad scroll receipt {line}"));
            }
            self.wait("STEP13_PROMPT", 2)?;
            println!("  {line}");
            self.pixels(n as usize, &[])?;
        }
        let mut soldiers = Vec::new();
        for _ in 0..2 {
            self.command("soldiers")?;
            self.wait("STEP12_SOLDIERS: PASS", 4)?;
            let line = self.wait("SOLDIERS10K cached=0 digest16=0x5351 ", 2)?;
            if !(1..=8336).contains(&number(&line, "kstack")?) {
                return Err(line);
            }
            println!("  {line}");
            self.wait("STEP13_PROMPT", 2)?;
            // W4 makes both large bursts fully dirty. A two-line append
            // moves *clean* rows, which distinguishes raw spans from plan.
            soldiers.push(format!("10,000 soldiers   work {} us   total {} us   stack {} B   digest 0x5351",
                number(&line, "work_us")?, number(&line, "total_us")?, number(&line, "kstack")?));
            self.pixels(rows, &soldiers)?;
        }
        self.command("edit")?;
        self.wait("EDIT_NORMAL key=28 ", 2)?;
        for (index, (key, mode, code, col, len)) in [
            ("i", "INSERT", 23, 0, 0),
            ("h", "INSERT", 35, 1, 1),
            ("e", "INSERT", 18, 2, 2),
            ("l", "INSERT", 38, 3, 3),
            ("l", "INSERT", 38, 4, 4),
            ("o", "INSERT", 24, 5, 5),
            ("backspace", "INSERT", 14, 4, 4),
            ("shift-1", "INSERT", 2, 5, 5),
            ("esc", "NORMAL", 1, 5, 5),
            ("h", "NORMAL", 35, 4, 5),
            ("left", "NORMAL", 75, 3, 5),
            ("right", "NORMAL", 77, 4, 5),
            ("l", "NORMAL", 38, 5, 5),
            ("esc", "NORMAL", 1, 5, 5),
            ("esc", "NORMAL", 1, 5, 5),
            ("esc", "NORMAL", 1, 5, 5),
            ("shift-semicolon", "COLON", 39, 5, 5),
            ("q", "QUIT", 16, 5, 5),
        ]
        .into_iter()
        .enumerate()
        {
            if matches!(index, 2 | 5 | 7 | 11 | 14) {
                self.action("mouse_move 4 -3")?;
            }
            self.key(key)?;
            let line = self.wait("EDIT_", 2)?;
            if line != format!("EDIT_{mode} key={code} row=0 col={col} line0_len={len}") {
                return Err(format!("editor {key}: {line}"));
            }
        }
        self.key("ret")?;
        let line = self.wait("EDIT_EXIT_OK ", 2)?;
        if line != "EDIT_EXIT_OK line0=\"hell!\"" {
            return Err(line);
        }
        self.wait("STEP13_PROMPT", 2)?;
        println!("  PASS [N15 N16] Esc x3 stayed in editor, 5 mouse movements, {line}");
        self.idle_mappings()?;
        let file = shot.to_str().ok_or("invalid screenshot path")?.replace('\\', "/");
        self.action(&format!("screendump \"{file}\""))?;
        let screen = fs::read(shot).map_err(|e| e.to_string())?;
        let header = format!("P6\n{width} {height}\n255\n");
        if !screen.starts_with(header.as_bytes()) || screen.len() != header.len() + width * height * 3 {
            return Err(format!("bad QMP screenshot {} bytes", screen.len()));
        }
        println!("  QMP screendump {file}");
        if let ConsoleMode::Wide = self.mode {
            let png = shot.with_file_name("qemu_console_1920x1200.png");
            let name = png.to_str().ok_or("invalid PNG path")?.replace('\\', "/");
            self.action(&format!("screendump \"{name}\" -f png"))?;
            let data = fs::read(&png).map_err(|e| e.to_string())?;
            if !data.starts_with(b"\x89PNG\r\n\x1a\n\0\0\0\rIHDR")
                || data.get(16..20) != Some(&(width as u32).to_be_bytes()[..])
                || data.get(20..24) != Some(&(height as u32).to_be_bytes()[..])
                || !data.ends_with(b"IEND\xaeB\x60\x82")
            {
                return Err("bad wide console PNG".into());
            }
            println!("  QMP screendump {name}");
        }
        self.command("reboot")?;
        Ok(self.sent)
    }
}

fn finish_console(obs: &HostQemuObservation, sent: u64) -> Result<(), String> {
    if !obs.shutdown_event_ok
        || !obs.clean_exit
        || obs.serial_diag.contains("FATAL")
        || obs.serial_diag.contains("PANIC")
    {
        return Err("console did not shut down cleanly".into());
    }
    let mut lines = obs.serial_diag.lines();
    let info = lines.find(|l| l.starts_with("INFO ")).ok_or("missing info")?;
    let before = number(info, "hugepool_free_before")?;
    let scroll = lines
        .find(|l| l.starts_with("SCROLL n=200 "))
        .ok_or("missing scroll")?;
    let line = lines
        .find(|l| l.starts_with("CONSOLE_REBOOT_CLEAN restore=ok "))
        .ok_or("missing clean reboot")?;
    console_hwm(line)?;
    if number(line, "keys")? != sent || number(line, "ring_dropped")? != 0 {
        return Err(format!("console keys expected {sent}: {line}"));
    }
    let pool = lines
        .find(|l| l.starts_with("STEP13_POOL_RETURN "))
        .ok_or("missing pool return")?;
    if number(pool, "before")? != before
        || number(pool, "free")? != before
        || !lines.any(|l| l.starts_with("KERNEL_PT_SWEEP_FINAL: OK "))
    {
        return Err("missing pool reclaim or final sweep".into());
    }
    println!("  {line}\n  {pool} final_sweep=ok guest_shutdown=true");
    let p95 = number(line, "p95")?;
    let total = number(scroll, "total_us")?;
    if p95 > 500 || total > 5000 {
        return Err(format!(
            "console time gate typing p95={p95}/500 scroll={total}/5000 us"
        ));
    }
    Ok(())
}

// Standalone host-ABI driver. Reuse blockc's actual Program, translate,
// compile, original packer and independent application reference. No JIT
// execution here. The reference runs before launching the guest.
const BLANG_REFERENCE: &str = r#"
fn main() -> Result<()> {
    let hello =
        std::fs::read_to_string("blockc/examples/hello_v3.block").map_err(|e| e.to_string())?;
    let mut bad = compile(&hello)?;
    let stmts = bad.p.stmts();
    let mut flat = [lower::ZERO; 512];
    let image = &mut bad.images[0].bytes;
    let pass = |b: &[u8], f: &mut [Op; 512]| {
        frame::s1_packed_with(b, &stmts, f) == block_emit_v3_ops::Gate::Pass
            && validator_v2::validate_block_v2(b, 512).is_ok()
    };
    ensure(pass(image, &mut flat), "control image rejected")?;
    image[0] ^= 0xff;
    ensure(!pass(image, &mut flat), "bad byte accepted")?;
    println!("BYTE_CONTROL");
    for (label, file, case, n) in [
        ("hello", "hello", None, 1),
        ("edited", "hello", None, 1),
        ("engine", "create_engine", Some(0), 3),
        ("fastcut", "fastcut_play", Some(3), 3),
        ("search", "fast_search", Some(9), 1),
        ("sort", "sort4096", Some(12), 1),
        ("soldiers", "soldiers_10k", None, 0),
    ] {
        let mut text = std::fs::read_to_string(format!("blockc/examples/{file}_v3.block"))
            .map_err(|e| e.to_string())?;
        if label == "edited" {
            text = text.replace("* 2", "* 3");
        }
        let c = compile(&text)?;
        let p = &c.p;
        let mut hashes = Vec::new();
        for img in &c.images {
            for word in sha256::sha256_bytes(&img.bytes).words {
                hashes.extend(word.to_be_bytes());
            }
        }
        let sum = sha256::sha256_bytes(&hashes).words;
        println!(
            "CODE {label} {} {} {:08x}{:08x} {}",
            p.name,
            c.images.len(),
            sum[0],
            sum[1],
            text.lines().count()
        );
        let inputs = || {
            if let Some(g) = case {
                reference::inputs(g, &p.layout.cap)
            } else {
                std::array::from_fn(|r| {
                    (0..p.layout.cap[r] as usize)
                        .map(|i| {
                            let x = (i + 1000 * r) as i64;
                            if r >= 16 {
                                0
                            } else {
                                match p.types[r].bytes() {
                                    1 => x & 255,
                                    4 => x & 0xffffffff,
                                    _ => x,
                                }
                            }
                        })
                        .collect()
                })
            }
        };
        let mut x = inputs();
        for beat in 1..=n {
            let mut mem = vec![0; ir::WORDS];
            for r in 0..32 {
                let len = x[r].len();
                mem[r * 4096..r * 4096 + len].copy_from_slice(&x[r]);
                mem[ir::ACTIVE + r] = len as i64;
            }
            let mut begin = 0;
            let statements = p.stmts();
            for img in &c.images {
                ensure(
                    ir::eval_program_v3(&p.layout, &mut mem, false, &statements[begin..img.end])
                        == Some(false),
                    "host evaluator",
                )?;
                begin = img.end;
            }
            let (expected, lens, scalar, fuel) = if let Some(g) = case {
                reference::expected(g, p, &x)
            } else {
                let mut answer = x.clone();
                let multiplier = if label == "hello" { 2 } else { 3 };
                answer[16] = x[0].iter().map(|i| i * multiplier).collect();
                (answer, p.layout.cap, 28 * multiplier, false)
            };
            ensure(!fuel && scalar == mem[ir::EXPORT], "independent scalar")?;
            let mut hash = 14695981039346656037u64;
            for r in 16..16 + p.outputs {
                let count = lens[r] as usize;
                ensure(
                    mem[ir::ACTIVE + r] == count as i64
                        && mem[r * 4096..r * 4096 + count] == expected[r][..count],
                    "independent output",
                )?;
                for &v in &expected[r][..count] {
                    hash = (hash ^ v as u64).wrapping_mul(1099511628211);
                }
            }
            let preview = expected[16]
                .iter()
                .take((lens[16] as usize).min(8))
                .map(i64::to_string)
                .collect::<Vec<_>>()
                .join(",");
            println!("BEAT {label} {beat} {scalar} {hash:016x} {preview}");
            let mut next = inputs();
            for &(r, d) in &p.tables {
                let r = r as usize;
                if let Some(d) = d {
                    let j = d as usize;
                    ensure(lens[j] == p.layout.cap[r], "table length")?;
                    next[r].clone_from(&expected[j]);
                } else {
                    ensure(p.carry.contains(&(r as u8)), "missing carry")?;
                    next[r].clone_from(&x[r]);
                }
            }
            x = next;
        }
    }
    Ok(())
}
"#;

#[derive(Clone, Debug, PartialEq)]
struct ExpectedBeat {
    scalar: i64,
    digest: String,
    preview: Vec<i64>,
}
#[derive(Debug)]
pub(crate) struct ExpectedCode {
    name: String,
    chunks: u64,
    sha: String,
    lines: u64,
    beats: Vec<ExpectedBeat>,
}
type Answers = std::collections::BTreeMap<String, ExpectedCode>;

fn compare_beat(a: &ExpectedBeat, b: &ExpectedBeat) -> Result<(), String> {
    if a.scalar != b.scalar {
        return Err("scalar".into());
    }
    if a.preview != b.preview {
        return Err("output".into());
    }
    if a.digest != b.digest {
        return Err("digest".into());
    }
    Ok(())
}
pub(crate) fn blang_answers(lock: &ToolLock, out: &Path) -> Result<Answers, String> {
    let root = out.parent().ok_or("missing root")?;
    let path = root.join("blockc/src/v3");
    let module = fs::read_to_string(path.join("mod.rs"))
        .map_err(|e| e.to_string())?
        .replace("\r\n", "\n");
    let (imports, _) = module
        .split_once("#[forbid(unsafe_code)]")
        .ok_or("blockc imports")?;
    let (_, types) = module.split_once("type Result<T>").ok_or("blockc types")?;
    let (body, _) = types.split_once("fn describe(").ok_or("blockc compile")?;
    let src = out.join("blang_reference.rs");
    let exe = out.join("blang_reference.exe");
    let mut code = format!("{imports}\n");
    for (name, file) in [
        ("front", root.join("kernel/core/src/blang_v3_front/mod.rs")),
        ("lower", path.join("lower.rs")),
        ("reference", path.join("reference.rs")),
    ] {
        code.push_str(&format!("#[path={file:?}] mod {name};\n"));
    }
    code.push_str(&format!(
        "use front::Ty;\nuse Ty::*;\ntype Result<T>{body}\n{BLANG_REFERENCE}"
    ));
    fs::write(&src, code).map_err(|e| e.to_string())?;
    let host = out.join("host-verified");
    let mut args = vec![
        "--sysroot".into(),
        lock.sysroot_dir.display().to_string(),
        "--edition=2021".into(),
        "-Coverflow-checks=on".into(),
        "-Copt-level=2".into(),
        "-Adead-code".into(),
        format!("-Ldependency={}", host.display()),
        format!("-Ldependency={}", lock.verus_host_dir.display()),
    ];
    for lib in [
        "block_ir_v3",
        "block_emit_v3_ctrl",
        "block_emit_v3_isa",
        "block_emit_v3_ops",
        "block_emit_v3_sem",
        "validator_v2",
        "sha256",
    ] {
        args.extend([
            "--extern".into(),
            format!("{lib}={}", host.join(format!("lib{lib}.rlib")).display()),
        ]);
    }
    args.extend([
        src.display().to_string(),
        "-o".into(),
        exe.display().to_string(),
    ]);
    let run = crate::runner::run_command_with_timeout(
        &lock.rustc_exe()?.path,
        &args,
        Some(root),
        &[("RUSTUP_TOOLCHAIN", &lock.toolchain_name)],
        Duration::from_secs(60),
    )?;
    if run.timed_out || run.exit_code != Some(0) {
        return Err(format!("reference compilation: {}", run.stderr));
    }
    let res = crate::runner::run_command_with_timeout(
        &exe,
        &[],
        Some(root),
        &[],
        Duration::from_secs(30),
    )?;
    if res.timed_out || res.exit_code != Some(0) {
        return Err(format!(
            "reference evaluator: {} {}",
            res.stdout, res.stderr
        ));
    }
    let mut answers = Answers::new();
    let mut lines = res.stdout.lines();
    if lines.next() != Some("BYTE_CONTROL") {
        return Err("missing S14-N8 byte control".into());
    }
    for l in lines {
        let bad = || format!("malformed reference {l}");
        match l.split_whitespace().collect::<Vec<_>>().as_slice() {
            ["CODE", key, name, count, sha, n] => {
                if answers
                    .insert(
                        key.to_string(),
                        ExpectedCode {
                            name: name.to_string(),
                            chunks: count.parse().map_err(|_| bad())?,
                            sha: sha.to_string(),
                            lines: n.parse().map_err(|_| bad())?,
                            beats: Vec::new(),
                        },
                    )
                    .is_some()
                {
                    return Err(bad());
                }
            }
            ["BEAT", key, beat, scalar, digest, values] => {
                let v = &mut answers.get_mut(*key).ok_or_else(bad)?.beats;
                if beat.parse::<usize>() != Ok(v.len() + 1) {
                    return Err(bad());
                }
                v.push(ExpectedBeat {
                    scalar: scalar.parse().map_err(|_| bad())?,
                    digest: digest.to_string(),
                    preview: values
                        .split(',')
                        .map(|s| s.parse().map_err(|_| bad()))
                        .collect::<Result<_, _>>()?,
                });
            }
            _ => return Err(bad()),
        }
    }
    for (k, n) in [
        ("hello", 1),
        ("edited", 1),
        ("engine", 3),
        ("fastcut", 3),
        ("search", 1),
        ("sort", 1),
        ("soldiers", 0),
    ] {
        if !answers.get(k).is_some_and(|a| {
            !a.name.is_empty()
                && (1..=128).contains(&a.lines)
                && a.beats.len() == n
                && (1..=8).contains(&a.chunks)
                && a.sha.len() == 16
        }) {
            return Err(format!("missing {k} host answer"));
        }
    }
    let a = &answers["hello"].beats[0];
    let b = &answers["edited"].beats[0];
    let mut s = a.clone();
    s.scalar ^= 1;
    let mut v = a.clone();
    v.preview[4] ^= 1;
    if compare_beat(a, a).is_err()
        || compare_beat(a, &s) != Err("scalar".into())
        || compare_beat(a, &v) != Err("output".into())
        || a.scalar == b.scalar
        || a.digest == b.digest
        || answers["hello"].sha == answers["edited"].sha
    {
        return Err("S14-N8 comparator control".into());
    }
    println!(
        "PASS [S14-N8] original accepted, scalar/output/chunk mutations rejected\n{}",
        res.stdout
    );
    Ok(answers)
}

#[derive(Clone, Copy, PartialEq)]
pub(crate) enum BlangMode {
    Release,
    Invalid,
    Fault,
}

pub(crate) fn run_blang(
    lock: &ToolLock,
    out: &Path,
    esp: &str,
    stem: &str,
    answers: &Answers,
    mode: BlangMode,
) -> Result<(), String> {
    run_observer(
        lock,
        out,
        esp,
        stem,
        Duration::from_secs(100),
        Some(ConsoleMode::Standard),
        Some((answers, mode)),
    )?;
    Ok(())
}

fn receipt_value<'a>(line: &'a str, key: &str) -> Result<&'a str, String> {
    let mut iter = line
        .split_whitespace()
        .filter_map(|s| s.strip_prefix(key)?.strip_prefix('='));
    match (iter.next(), iter.next()) {
        (Some(v), None) => Ok(v),
        _ => Err(format!("expected one {key}: {line}")),
    }
}
fn stack14(line: &str) -> Result<(), String> {
    if !(1..=8600).contains(&number(line, "kstack")?) {
        return Err(format!("STEP14 stack gate {line}"));
    }
    Ok(())
}
fn selfhost(line: &str) -> Result<(), String> {
    if !line.starts_with("STEP14_SELFHOST: PASS compile_us=")
        || !line.contains(" sha_match=1 neg=OK ")
        || number(line, "total_us")? > 2_000_000
        || number(line, "chunks")? != 1
        || number(line, "scalar")? != 4096
        || number(line, "pool_free")? != 9
        || number(line, "pool_free")? != number(line, "pool_before")?
        || number(line, "v1l_free_before")? != 48
        || number(line, "v1l_free_after")? != 48
        || number(line, "compile_us")?.saturating_add(number(line, "run_us")?)
            > number(line, "total_us")?
    {
        return Err(format!("self-host receipt {line}"));
    }
    stack14(line)
}
fn code14(line: &str, want: &ExpectedCode) -> Result<(), String> {
    if !line.starts_with("STEP14_COMPILE: OK ")
        || receipt_value(line, "sha16")? != want.sha
        || receipt_value(line, "chunks")? != format!("{}/8", want.chunks)
        || number(line, "window_cut")? != 0
        || receipt_value(line, "name")? != want.name
        || number(line, "insns")? == 0
        || number(line, "bytes")? == 0
    {
        return Err(format!("compile {}: {line}", want.name));
    }
    for key in ["us", "ro", "rw", "out"] {
        number(line, key)?;
    }
    stack14(line)
}
fn match14(
    line: &str,
    out: &str,
    expected: &ExpectedBeat,
    n: usize,
    reference: &str,
) -> Result<(), String> {
    if !line.starts_with("STEP14_RUN: OK ")
        || number(line, "beats")? != n as u64
        || receipt_value(line, "ref")? != reference
    {
        return Err(format!("beat {n} ref={reference} {line}"));
    }
    stack14(line)?;
    for key in ["compile_us", "run_us", "smi"] {
        number(line, key)?;
    }
    let values = out
        .strip_prefix("out[0][0..8] = [")
        .and_then(|s| s.strip_suffix(']'))
        .ok_or_else(|| out.to_owned())?;
    let got = ExpectedBeat {
        scalar: receipt_value(line, "scalar")?
            .parse()
            .map_err(|_| line.to_string())?,
        digest: receipt_value(line, "digest")?.into(),
        preview: values
            .split(", ")
            .map(|x| x.parse().map_err(|_| out.to_owned()))
            .collect::<Result<_, _>>()?,
    };
    compare_beat(expected, &got)
        .map_err(|k| format!("beat {n} {k} mismatch: {got:?} expected {expected:?}"))
}

impl ConsoleProbe<'_> {
    fn send14(&mut self, key: &str) -> Result<(), String> {
        self.action(&format!("sendkey {key} 12"))?;
        self.sent += 1;
        thread::sleep(Duration::from_millis(38));
        Ok(())
    }
    fn type14(&mut self, text: &str) -> Result<(), String> {
        for ch in text.chars() {
            let key = match ch {
                ' ' => "spc",
                ':' => "shift-semicolon",
                ';' => "semicolon",
                '@' => "shift-2",
                '{' => "shift-bracket_left",
                '}' => "shift-bracket_right",
                '[' => "bracket_left",
                ']' => "bracket_right",
                '(' => "shift-9",
                ')' => "shift-0",
                '=' => "equal",
                '+' => "shift-equal",
                'a'..='z' | '0'..='9' => {
                    self.send14(&ch.to_string())?;
                    continue;
                }
                _ => return Err(format!("unmapped key {ch}")),
            };
            self.send14(key)?;
        }
        Ok(())
    }
    fn cmd14(&mut self, text: &str) -> Result<(), String> {
        self.type14(text)?;
        self.send14("ret")
    }
    fn prompt14(&mut self) -> Result<(), String> {
        self.wait("STEP13_PROMPT", 4).map(|_| ())
    }
    fn receipt14(&mut self) -> Result<String, String> {
        let l = self.wait("STEP14_", 5)?;
        println!("  {l}");
        Ok(l)
    }
    fn load14(&mut self, key: &str, want: &ExpectedCode) -> Result<(), String> {
        self.cmd14(&format!("load {key}"))?;
        let line = self.wait("LOADED ", 3)?;
        if line != format!("LOADED {key} lines={}", want.lines) {
            return Err(line);
        }
        self.prompt14()
    }
    fn compile14(&mut self, key: &str, a: &Answers) -> Result<(), String> {
        self.load14(key, &a[key])?;
        self.cmd14("compile")?;
        code14(&self.receipt14()?, &a[key])?;
        self.prompt14()
    }
    fn edit14(&mut self, insert: &str) -> Result<(), String> {
        self.cmd14("edit")?;
        self.wait("EDIT_NORMAL key=28 row=0 col=0 ", 2)?;
        self.type14("jjj")?;
        if insert.is_empty() {
            self.send14("end")?;
            self.type14("hhxi3")?;
        } else {
            self.type14("i")?;
            self.type14(insert)?;
        }
        self.send14("esc")?;
        self.cmd14(":q")?;
        self.wait("EDIT_EXIT_OK ", 3)?;
        self.prompt14()
    }
    fn run14(&mut self, want: &ExpectedCode, edited: bool, beats: usize) -> Result<(), String> {
        if beats == 1 {
            self.cmd14("run")?;
        } else {
            self.cmd14(&format!("live {beats}"))?;
        }
        if edited {
            code14(&self.receipt14()?, want)?;
        }
        for n in 1..=beats {
            let row = self.receipt14()?;
            let out = self.wait("out[", 3)?;
            println!("  {out}");
            let expected = &want.beats[n - 1];
            let reference = if want.name == "Hello" {
                "NONE"
            } else if expected == &want.beats[0] {
                "MATCH"
            } else {
                "MISMATCH"
            };
            match14(&row, &out, expected, n, reference)?;
        }
        self.prompt14()
    }
    fn soldiers14(&mut self) -> Result<(), String> {
        self.cmd14("soldiers")?;
        self.wait("STEP12_SOLDIERS: PASS", 5)?;
        let row = self.wait("SOLDIERS10K cached=0 digest16=0x5351 ", 2)?;
        if !(1..=8336).contains(&number(&row, "kstack")?) {
            return Err(format!("soldiers stack {row}"));
        }
        println!("  {row}");
        self.prompt14()
    }
    fn trace14(&self) -> Result<Vec<TcgException>, String> {
        let mut last_err = String::new();
        for attempt in 0..5 {
            let trace = fs::read_to_string(self.log.with_extension("int.log"))
                .map_err(|e| e.to_string())?;
            match parse_tcg_int_log(&trace) {
                Ok(parsed) => {
                    let entries: Vec<_> = parsed.into_iter().filter(|e| e.cpl == 3).collect();
                    if entries.is_empty() {
                        return Err("missing TCG baseline before blang command".into());
                    }
                    return Ok(entries);
                }
                Err(e) => {
                    last_err = e;
                    if attempt < 4 {
                        thread::sleep(Duration::from_millis(25));
                    }
                }
            }
        }
        Err(last_err)
    }
    fn exercise14(&mut self, shot: &Path, a: &Answers, which: BlangMode) -> Result<u64, String> {
        use BlangMode::*;
        let boot = self.wait("STEP14_SELFHOST:", 27)?;
        println!("  {boot}");
        selfhost(&boot)?;
        self.wait("STEP13_CONSOLE_READY kbd=polled mode=ready ccb_irq1=0 ccb_irq12=0 aux_dis=1 xlat=1 cols=106 rows=29 pitch=1280 fmt=1 ",2)?;
        self.action("sendkey shift 40")?;
        self.wait("STEP13_CONSOLE_INTERACTIVE", 2)?;
        thread::sleep(Duration::from_millis(90));
        self.cmd14("apps")?;
        for key in ["hello", "sort", "engine", "fastcut", "search", "soldiers"] {
            self.wait(&format!("{key} lines={}", a[key].lines), 2)?;
        }
        self.prompt14()?;
        self.compile14("hello", a)?;
        if which != Release {
            let start = self.trace14()?.len();
            self.cmd14("run")?;
            let row = self.receipt14()?;
            self.prompt14()?;
            stack14(&row)?;
            let trace = self.trace14()?;
            let events = trace.get(start..).ok_or("trace truncated")?;
            if !row.starts_with("STEP14_RUN_ERR ")
                || number(&row, "uninstalled")? != 1
                || number(&row, "audit")? != 1
            {
                return Err(row);
            }
            if which == Invalid {
                if receipt_value(&row, "kind")? != "Install"
                    || receipt_value(&row, "reason")? != "Invalid"
                    || number(&row, "entries")? != 0
                    || !events.is_empty()
                {
                    return Err(format!("N6 {row} TCG={events:?}"));
                }
            } else {
                let [e] = events else {
                    return Err(format!("N7 TCG {events:?}"));
                };
                let cr2 = parse_hex_after(&row, "cr2=0x").ok_or("N7 missing CR2")?;
                if receipt_value(&row, "kind")? != "Fault"
                    || number(&row, "vec")? != 14
                    || number(&row, "err")? & 2 == 0
                    || number(&row, "entries")? != 1
                    || number(&row, "withheld")? != 1
                    || !(BASE + 0x8000..BASE + 0x9000).contains(&cr2)
                    || e.vec != 14
                    || e.err != 7
                    || e.err as u64 != number(&row, "err")?
                    || e.cr2 != Some(cr2)
                    || e.ip != BASE + 10
                    || parse_hex_after(&row, "rip=0x") != Some(e.ip)
                {
                    return Err(format!("N7 {row} TCG={e:?}"));
                }
            }
            println!("  variant TCG new CPL3 exits={} {events:x?}", events.len());
            self.run14(&a["hello"], false, 1)?;
        } else {
            self.run14(&a["hello"], false, 1)?;
            self.edit14("")?;
            self.run14(&a["edited"], true, 1)?;
            self.cmd14("inspect")?;
            self.wait("window_cut=0", 2)?;
            self.wait("chunk=0 ", 2)?;
            self.prompt14()?;
            let file = shot.with_extension("png");
            let file = file.to_str().ok_or("PNG path")?.replace('\\', "/");
            self.action(&format!("screendump \"{file}\" -f png"))?;
            let png = fs::read(&file).map_err(|e| e.to_string())?;
            if !png.starts_with(b"\x89PNG\r\n\x1a\n\0\0\0\rIHDR")
                || !png.ends_with(b"IEND\xaeB\x60\x82")
                || png.get(16..24) != Some(&[0, 0, 5, 0, 0, 0, 3, 32][..])
            {
                return Err("invalid 1280x800 PNG".into());
            }
            println!("  QMP screendump {file}");
            for (label, insert, msg) in [
                ("a", "@", "unknown punctuation"),
                (
                    "b",
                    "let b:u8[1]=fill(0);let x=values[b[0]];",
                    "index width",
                ),
                (
                    "c",
                    "let c=1;let a:i64[4096]=fill(0);let b:i64[4096]=fill(1);repeat up to 4096 while(c){a=b+1;b=a+2;a=b+3;b=a+4;a=b+5;b=a+6;a=b+7;b=a+8;}",
                    "Timeout",
                ),
            ] {
                self.edit14(insert)?;
                let before = self.trace14()?.len();
                self.cmd14("run")?;
                let mut row = self.receipt14()?;
                stack14(&row)?;
                if label == "c" {
                    if !row.starts_with("STEP14_COMPILE: OK ") {
                        return Err(row);
                    }
                    row = self.receipt14()?;
                    if !row.starts_with("STEP14_RUN_ERR kind=Timeout ")
                        || number(&row, "withheld")? != 1
                        || number(&row, "uninstalled")? != 1
                        || number(&row, "audit")? != 1
                        || number(&row, "entries")? != 1
                    {
                        return Err(row);
                    }
                    stack14(&row)?;
                } else if !row.starts_with("STEP14_COMPILE_ERR line=4 col=")
                    || number(&row, "col")? != if label == "a" { 1 } else { 27 }
                    || !row.contains(&format!(" msg={msg} "))
                    || number(&row, "installs")? != 0
                {
                    return Err(row);
                }
                self.prompt14()?;
                let trace = self.trace14()?;
                let extra = trace.get(before..).ok_or("TCG shortened")?;
                if label == "c" {
                    if extra.len() != 1 || extra[0].vec != 0x40 || number(&row, "vec")? != 64 {
                        return Err(format!("N5c missing beat interrupt {extra:x?}"));
                    }
                } else if !extra.is_empty() {
                    return Err(format!("N5{label} unexpected CPL3 entry"));
                }
                self.load14("hello", &a["hello"])?;
                self.edit14("")?;
                self.run14(&a["edited"], true, 1)?;
                println!("PASS [S14-N5{label}] {msg} recovered");
            }
            self.compile14("engine", a)?;
            self.run14(&a["engine"], false, 1)?;
            for key in ["soldiers", "sort", "fastcut", "search"] {
                self.compile14(key, a)?;
                if key == "fastcut" {
                    self.run14(&a[key], false, 3)?;
                }
            }
            self.soldiers14()?;
            self.run14(&a["search"], false, 1)?;
            self.soldiers14()?;
            self.compile14("engine", a)?;
            self.run14(&a["engine"], false, 3)?;
        }
        self.cmd14("reboot")?;
        Ok(self.sent)
    }
}

fn finish14(obs: &HostQemuObservation, sent: u64, which: BlangMode) -> Result<(), String> {
    let log = &obs.serial_diag;
    if !obs.shutdown_event_ok
        || !obs.clean_exit
        || log.contains("FATAL")
        || log.contains("PANIC")
        || log.matches("STEP13_CONSOLE_INTERACTIVE").count() != 1
        || log.matches("STEP14_SELFHOST:").count() != 1
        || log.contains("STEP14_SELFHOST: FAIL")
    {
        return Err("blang session failure".into());
    }
    let mut lines = log.lines();
    let exit = lines
        .find(|l| l.starts_with("CONSOLE_REBOOT_CLEAN restore=ok "))
        .ok_or("blang restore")?;
    let h = console_hwm(exit)?;
    if number(exit, "STEP14_KSTACK_HWM")? != h
        || number(exit, "ring_dropped")? != 0
        || number(exit, "keys")? != sent
    {
        return Err(format!("session receipt expected {sent} {exit}"));
    }
    let pool = lines
        .find(|l| l.starts_with("STEP13_POOL_RETURN "))
        .ok_or("blang pool")?;
    if number(pool, "free")? != number(pool, "before")?
        || number(pool, "before")? != 11
        || !lines.any(|l| l.starts_with("KERNEL_PT_SWEEP_FINAL: OK "))
    {
        return Err(format!("blang reclamation {pool}"));
    }
    println!("  {exit}\n  {pool} final_sweep=ok");
    match which {
        BlangMode::Release => Ok(()),
        BlangMode::Invalid => Err(format!(
            "blang install refused: Invalid entries=0 recovered stack={h}"
        )),
        BlangMode::Fault => Err(format!(
            "blang ring3 fault vec=14 recovered withheld=1 stack={h}"
        )),
    }
}
