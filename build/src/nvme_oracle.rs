//! Storage checks run with the guest stopped. Physical addresses come from
//! QMP, map relocation, and the SLPT walk. Serial is a cross-check only.
use super::{parse_xp_values, qmp_hmp, HostQemuObservation, PA, XD};
use crate::sha256::{sha256_bytes, to_hex};
use std::{
    fs,
    io::BufReader,
    net::TcpStream,
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

type Check<T = ()> = Result<T, String>;
const M: u64 = 1 << 20;
const ECAM: u64 = 0xe0000000;
const DMAR: u64 = 0xfed90000;
const KAT: &str = "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0";
const FAULT: &str = "esp-nvme-dma-fault";
const POS: &str = "esp-nvme-ro";
const HIGH: &str = "esp-nvme-high";
const TWO: &str = "esp-nvme-two";
const FATAL: &str = "esp-nvme-fatal";

pub(super) struct Fixture {
    image: String,
    raw: PathBuf,
    trace: PathBuf,
    digest: [u8; 32],
    map: PathBuf,
}

fn io(e: std::io::Error) -> String {
    e.to_string()
}
impl Fixture {
    pub(super) fn prepare(out: &Path, name: &str, cmd: &mut Command) -> Check<Option<Self>> {
        if !matches!(name, POS | FAULT | FATAL | HIGH | TWO) {
            return Ok(None);
        }
        let raw = out.join(format!("{name}.raw"));
        let trace = out.join(format!("{name}.trace"));
        let map = out.join(format!("kernel-{name}.map"));
        let mut data = Vec::with_capacity(4194304);
        let mut x = 0xb6e191cdu32;
        for _ in 0..1048576 {
            x ^= x << 13;
            x ^= x >> 17;
            x ^= x << 5;
            data.extend_from_slice(&x.to_le_bytes());
        }
        let digest = sha256_bytes(&data);
        fs::write(&raw, &data).map_err(io)?;
        let stderr = fs::File::create(&trace).map_err(io)?;
        cmd.stderr(Stdio::from(stderr));
        cmd.args([
            "-drive",
            &format!("id=nvme0,if=none,format=raw,file={}", raw.display()),
            "-device",
            "nvme,drive=nvme0,serial=CREATEOS12,bus=pcie.0,addr=0x04",
            "-trace",
            "pci_nvme_*",
        ]);
        if name == TWO {
            let other = out.join("esp-nvme-two-b.raw");
            fs::write(&other, &data).map_err(io)?;
            cmd.args([
                "-drive",
                &format!("id=nvme1,if=none,format=raw,file={}", other.display()),
                "-device",
                "nvme,drive=nvme1,serial=CREATEOS12B,bus=pcie.0,addr=0x05",
            ]);
        }
        Ok(Some(Self {
            image: name.into(),
            raw,
            trace,
            digest,
            map,
        }))
    }

    pub(super) fn frozen(
        &self,
        o: &HostQemuObservation,
        writer: &mut TcpStream,
        reader: &mut BufReader<TcpStream>,
    ) -> Check {
        let name = self.image.as_str();
        let pci = qmp_hmp(writer, reader, "info pci")?;
        fs::write(self.raw.with_extension("pci.txt"), &pci).map_err(io)?;
        let mut mem = |a: u64, n: usize, fmt: &str| -> Check<Vec<u64>> {
            let v = parse_xp_values(&qmp_hmp(writer, reader, &format!("xp /{n}{fmt}x 0x{a:x}"))?);
            if v.len() != n {
                return Err(format!(
                    "short QMP read at {a:#x}, wanted {n} got {}",
                    v.len()
                ));
            }
            Ok(v)
        };
        let mut bar = 0;
        for df in if name == TWO {
            &[32u64, 40][..]
        } else {
            &[32u64][..]
        } {
            let cfg = ECAM + (*df << 12);
            let d = mem(cfg, 6, "w")?;
            if d[2] >> 8 != 0x010802 || d[4] & 7 != 4 {
                return Err(format!("NVMe config {df:#x}: {d:x?}"));
            }
            let pa = (d[4] & !15) | (d[5] << 32);
            let end = pa.checked_add(16384).ok_or("BAR overflow")?;
            println!(
                "  [QMP] {name} devfn={df:#x} BAR0={pa:#x} end={end:#x} cmd={:#x}",
                d[1] & 65535
            );
            if name == HIGH {
                if pa != 0xc000000000 || d[1] & 4 != 0 {
                    return Err("default high BAR control".into());
                }
            } else if pa == 0 || end > 36 << 30 || pa & 4095 != 0 {
                return Err("BAR outside PD_LOW".into());
            } else if name == TWO {
                if d[1] & 4 != 0
                    || mem(pa + 0x14, 1, "w")?[0] & 1 != 0
                    || mem(pa + 0x1c, 1, "w")?[0] & 1 != 0
                {
                    return Err("two-device quarantine".into());
                }
            } else if d[1] & 0x507 != 0x406 {
                return Err("NVMe PCI command readback".into());
            }
            if matches!(name, POS | FAULT | FATAL) {
                // Read the endpoint independently of the HAL's diagnostics.
                let mut next = mem(cfg + 0x34, 1, "b")?[0] & 0xfc;
                let mut device_ctl = None;
                for _ in 0..48 {
                    if next == 0 {
                        break;
                    }
                    if !(0x40..=0xfc).contains(&next) {
                        return Err("PCI capability offset".into());
                    }
                    let cap = mem(cfg + next, 1, "w")?[0];
                    match cap & 255 {
                        5 if cap & (1 << 16) != 0 => return Err("MSI still live".into()),
                        0x11 if cap & (1 << 31) != 0 => return Err("MSI-X still live".into()),
                        0x10 => device_ctl = Some(mem(cfg + next + 8, 1, "w")?[0] & 65535),
                        _ => {}
                    }
                    next = (cap >> 8) & 0xfc;
                }
                let ctl = device_ctl.ok_or("missing PCIe Device Control")?;
                if next != 0 || ctl & 0x0a0f != 0 {
                    return Err(format!("PCIe controls {ctl:#x}"));
                }
                println!(
                    "  [QMP] Device Control={ctl:#x}, SERR/Phantom/No Snoop/errors/MSI/MSI-X clear"
                );
            }
            if *df == 32 {
                bar = pa;
            }
        }
        if !o.dmar_unmapped
            || !o.ecam_unmapped
            || o.vtd_gsts & 0xc7800000 != 0xc7000000
            || !o.vtd_irt_all_zero
            || o.vtd_irta & 15 != 7
            || o.cr3 == 0
        {
            return Err("NVMe MMU/TE/IR seal".into());
        }
        if matches!(name, HIGH | TWO) {
            return if o.vtd_root_all_zero && o.vtd_rtaddr != 0 {
                Ok(())
            } else {
                Err("negative root".into())
            };
        }
        let status = mem(bar + 0x1c, 1, "w")?[0];
        if status & 12 != 8 || mem(bar + 0x14, 1, "w")?[0] & 0xc001 != 0x4001 {
            return Err(format!("CC/SHST {status:#x}"));
        }
        if name == FATAL {
            return Ok(());
        }
        let fsts = mem(DMAR + 0x34, 1, "w")?[0];
        let cap = mem(DMAR + 8, 1, "g")?[0];
        let map = fs::read_to_string(&self.map).map_err(io)?;
        let sym = |key: &str| -> Check<u64> {
            let tail = format!("{}{key}", key.len());
            let mut hits = map.lines().filter_map(|line| {
                let mut f = line.split_whitespace();
                f.next()?;
                let s = f.next()?.split('.').next()?;
                if s != key && !(s.starts_with("_R") && s.ends_with(&tail)) {
                    return None;
                }
                u64::from_str_radix(f.next()?, 16).ok()
            });
            match (hits.next(), hits.next()) {
                (Some(a), None) => Ok(a),
                _ => Err(format!("ambiguous/missing {key}")),
            }
        };
        let gdt = sym("KPTI_GDT_PAGE")?;
        let lookup = |key: &str| -> Check<u64> {
            let p = sym(key)?.wrapping_sub(gdt).wrapping_add(o.gdt_base);
            if p < 0x100000 || p & !PA != 0 {
                return Err(format!("map {key} {p:#x}"));
            }
            Ok(p)
        };
        let mut xp = |a, n| mem(a, n, "g");
        let root = lookup("VTD_NVME_ROOT")?;
        let ctx = lookup("VTD_NVME_CTX")?;
        let l4 = lookup("SLPT_L4")?;
        let l3 = lookup("SLPT_L3")?;
        let l2 = lookup("SLPT_L2")?;
        let l1 = lookup("SLPT_L1")?;
        if o.vtd_rtaddr != root {
            return Err("RTADDR is not NVMe root".into());
        }
        let mut pages = vec![root, ctx, l4, l3, l2, l2 + 4096, l1];
        for s in [
            "VTD_ROOT_TABLE",
            "VTD_IRT_TABLE",
            "VTD_IGPU_ROOT",
            "VTD_IGPU_CTX",
            "VTD_IGPU_SLPT_L4",
            "VTD_IGPU_SLPT_L3",
            "VTD_IQ0_PAGE",
            "VTD_IQ1_PAGE",
            "VTD_QI_STATUS",
        ] {
            pages.push(lookup(s)?);
        }
        for j in 0..4 {
            pages.push(lookup("VTD_IGPU_SLPT_L2")? + 4096 * j);
        }
        pages.sort_unstable();
        pages.dedup();
        if pages.len() != 20 {
            return Err("VT-d page alias".into());
        }
        for p in pages {
            let mut t = o.cr3;
            for shift in [39, 30, 21] {
                let w = xp(t + ((p >> shift) & 511) * 8, 1)?[0];
                if w & !PA & !0x20 != 3 || w & PA == 0 {
                    return Err(format!("bad kernel link {p:#x} {w:#x}"));
                }
                t = w & PA;
            }
            if xp(t + ((p >> 12) & 511) * 8, 1)?[0] & !0x60 != p | XD | 1 {
                return Err(format!("not S_RO {p:#x}"));
            }
        }
        // The entire 256 MiB ECAM aperture must be absent.
        let pdpt = xp(o.cr3, 1)?[0] & PA;
        let pd = xp(pdpt + 3 * 8, 1)?[0];
        if pd & 0x81 != 1 || xp((pd & PA) + 256 * 8, 128)?.iter().any(|v| v & 1 != 0) {
            return Err("ECAM PDE present".into());
        }
        let mut expected = vec![0u64; 512];
        expected[0] = ctx | 1;
        if xp(root, 512)? != expected {
            return Err("extra/missing root entry".into());
        }
        expected[0] = 0;
        let ct = xp(ctx, 512)?;
        let aw = ct[65] & 7;
        if aw != 2 {
            return Err("context AW".into());
        }
        expected[64] = l4 | 1;
        expected[65] = 0x200 | aw;
        if ct != expected {
            return Err("context SID/FPD/T/DID/reserved".into());
        }
        expected.fill(0);
        expected[0] = l3 | 3;
        if xp(l4, 512)? != expected {
            return Err("SLPT L4".into());
        }
        let leaves = xp(l1, 512)?;
        let base = leaves[0] & PA;
        if base < 2 * M || base % (2 * M) != 0 || base + 32 * M > 256 * M {
            return Err("bad carve base".into());
        }
        for j in 0..512usize {
            let w = if j > 20 {
                0
            } else {
                (base + j as u64 * 4096) | if matches!(j, 1 | 3 | 20) { 2 } else { 1 }
            };
            if leaves[j] != w {
                return Err(format!("queue leaf/guard {j}"));
            }
        }
        expected.fill(0);
        expected[(base >> 30) as usize] = l2 | 3;
        if xp(l3, 512)? != expected {
            return Err("SLPT L3".into());
        }
        expected.fill(0);
        let first = (base >> 21) as usize;
        expected[first] = l1 | 3;
        for i in 1..=4 {
            expected[first + i] = (base + i as u64 * 2 * M) | 130;
        }
        if xp(l2, 512)? != expected || xp(l2 + 4096, 512)?.iter().any(|v| *v != 0) {
            return Err("SLPT L2 or protected alias".into());
        }
        println!("  [QMP] RTADDR={root:#x} root/context absent=255/256 each SID=0x20 DID=2 T=0 AW={aw} links=RW SQ/PRP=R CQ/data=W guard=491 protected=11 absent, S_RO=20 ECAM/DMAR absent FSTS={fsts:#x}");
        if name == FAULT {
            let addr = lookup("KERNEL_SECRET_PAGE")?;
            let fro = ((cap >> 24) & 1023) * 16;
            let rec = xp(DMAR + fro, 2)?;
            if fsts & 2 == 0
                || rec[1] >> 63 != 1
                || rec[1] & 65535 != 32
                || rec[0] >> 12 != addr >> 12
                || xp(addr, 512)?.iter().any(|&w| w != 0xa5a5_a5a5_a5a5_a5a5)
            {
                return Err(format!("DMA fault mismatch FSTS={fsts:#x} FRO={fro:#x} rec={rec:x?} expected={addr:#x}"));
            }
            println!(
                "  [QMP] PPF=1 F=1 SID=0x20 FI={:#x} FRO={fro:#x} A5=512/512 untouched",
                addr >> 12
            );
        } else {
            if fsts & 127 != 0 {
                return Err(format!("unexpected FSTS={fsts:#x}"));
            }
            let mut bytes = Vec::with_capacity(4194304);
            for k in 0..128 {
                for w in xp(base + 10 * M + k * 32768, 4096)? {
                    bytes.extend_from_slice(&w.to_le_bytes());
                }
            }
            let actual = sha256_bytes(&bytes);
            if actual != self.digest {
                return Err(format!("protected copy digest {}", to_hex(&actual)));
            }
            println!(
                "  [QMP] ProtectedPool={:#x} bytes={} sha256={}",
                base + 10 * M,
                bytes.len(),
                to_hex(&actual)
            );
        }
        Ok(())
    }

    pub(super) fn finish(&self, o: &HostQemuObservation, int_txt: &str) -> Check {
        let log = &o.serial_diag;
        if !o.shutdown_event_ok || !o.clean_exit {
            return Err(format!("NVMe guest did not exit\n{log}"));
        }
        let mut trace = fs::read_to_string(&self.trace).map_err(io)?;
        for row in int_txt.lines().filter(|s| s.contains("pci_nvme_")) {
            trace.push_str(row);
            trace.push('\n');
        }
        let after = fs::read(&self.raw).map_err(io)?;
        if sha256_bytes(&after) != self.digest {
            return Err("writable NVMe media changed".into());
        }
        let name = self.image.as_str();
        if matches!(name, HIGH | TWO) {
            if !log.contains("NVME_STAGE12_1: SKIPPED")
                || !log.contains("vtd_ro=13")
                || !log.contains("NVME_VTD: units=0")
                || log.contains("FATAL")
                || (name == HIGH && !log.contains("NVME_BAR_REJECT"))
                || (name == TWO && log.matches(" quiet=1 cmd=").count() != 2)
            {
                return Err(format!("quarantine boot {name}\n{log}"));
            }
            super::check_soldier_serial(log)?;
            println!(
                "PASS [{}] {name} no NVMe, BME=0, vtd_root_all_zero=true",
                if name == TWO { "C17" } else { "C5" }
            );
            return Ok(());
        }
        if name == FATAL {
            let (_, last) = trace
                .rsplit_once("pci_nvme_mmio_start_success")
                .ok_or("missing fatal enable")?;
            if !last.contains("pci_nvme_mmio_shutdown_set")
                || !log.contains("FATAL: planted live NVMe")
                || log.contains("NVME_STAGE12_1: PASS")
            {
                return Err("C3 emergency shutdown absent".into());
            }
            println!("PASS [C3] live fatal, controller enabled then shutdown_set, SHST=2 before guest shutdown");
            return Ok(());
        }
        if log.contains("FATAL")
            || log.contains("PANIC")
            || !log.contains("vtd_ro=20")
            || !log.contains("NVME_STAGE12_1: PASS nvme_shutdown_ok=1 vtd_wo_active=1")
        {
            return Err(format!("NVMe boot incomplete\n{log}"));
        }
        super::check_soldier_serial(log)?;
        let hwm = log
            .lines()
            .find_map(|s| s.strip_prefix("V1L_KSTACK_HWM: ")?.parse::<u64>().ok());
        if !matches!(hwm, Some(1..=8600)) || !log.contains("vtd_ro=20 xsave_ro=1 kpt_upper_ro=39") {
            return Err(format!("V1L stack or final PT sweep failed: {hwm:?}"));
        }
        let count = check_trace(&trace)?;
        if name == FAULT {
            if count != 1 || !log.contains("NVME_FAULT_SENT") {
                return Err("one fault command required".into());
            }
        } else {
            if !log.contains(&format!("nvme_read_sha256={}", to_hex(&self.digest)))
                || !log.contains(" nvme_mbps=")
                || !log.contains(" sha256_mbps=")
                || !log.contains(&format!("NVME_SHA_KAT: bytes=1000000 digest={KAT}"))
            {
                return Err("NVMe serial digest".into());
            }
            for n in [3usize, 55, 56, 63, 64, 4097] {
                let data = if n == 3 {
                    b"abc".to_vec()
                } else {
                    vec![b'a'; n]
                };
                if !log.contains(&format!(
                    "NVME_SHA_KAT: bytes={n} digest={}",
                    to_hex(&sha256_bytes(&data))
                )) {
                    return Err(format!("missing KAT {n}"));
                }
            }
        }
        println!("  [trace] shutdown_set SHST=2 reads={count} prohibited=0 writable copy unchanged sha256={}",to_hex(&self.digest));
        for line in log
            .lines()
            .filter(|line| line.starts_with("NVME_") || line.contains("KSTACK_HWM"))
        {
            println!("  {line}");
        }
        Ok(())
    }
}

fn check_trace(text: &str) -> Check<usize> {
    let mut admin = Vec::new();
    let mut reads = 0;
    let mut started = false;
    let mut closed = false;
    for row in text.lines() {
        let Some(pos) = row.find("pci_nvme_") else {
            continue;
        };
        let fields = row[pos..].split_whitespace().collect::<Vec<_>>();
        let field = |s: &str| {
            fields
                .windows(2)
                .find(|w| w[0] == s)
                .map(|w| w[1])
                .ok_or_else(|| format!("incomplete NVMe event {row}"))
        };
        match fields[0] {
            "pci_nvme_write" | "pci_nvme_flush_ns" | "pci_nvme_dsm" => {
                return Err(format!("prohibited event {row}"))
            }
            "pci_nvme_mmio_start_success" => {
                started = true;
                closed = false;
                admin.clear();
                reads = 0;
            }
            "pci_nvme_mmio_shutdown_set" => {
                closed = true;
            }
            "pci_nvme_admin_cmd" | "pci_nvme_io_cmd" => {
                let id = field("sqid")?;
                let op = u8::from_str_radix(field("opc")?.trim_start_matches("0x"), 16)
                    .map_err(|e| e.to_string())?;
                match (fields[0], id, op) {
                    ("pci_nvme_admin_cmd", "0", 1 | 2 | 5 | 6) => admin.push(op),
                    ("pci_nvme_io_cmd", "1", 2) => reads += 1,
                    _ => return Err(format!("queue or opcode mismatch {row}")),
                }
            }
            _ => {}
        }
    }
    if !started || !closed || admin != [6, 6, 2, 5, 1] || reads == 0 {
        return Err(format!(
            "NVMe trace coverage enable={started} shutdown={closed} admin={admin:?} reads={reads}"
        ));
    }
    Ok(reads)
}
pub(crate) fn trace_control() -> Check {
    let mut clean = String::from("pci_nvme_mmio_start_success\n");
    for op in [6, 6, 2, 5, 1] {
        clean += &format!("pci_nvme_admin_cmd cid 0 sqid 0 opc 0x{op:x}\n");
    }
    clean += "pci_nvme_io_cmd cid 0 nsid 0x1 sqid 1 opc 0x2\npci_nvme_mmio_shutdown_set\n";
    check_trace(&clean)?;
    for bad in [
        "pci_nvme_write cid 0",
        "pci_nvme_flush_ns nsid 1",
        "pci_nvme_dsm nr 1",
        "pci_nvme_io_cmd cid 0 sqid 1 opc 0x1",
        "pci_nvme_admin_cmd cid 0 sqid 0 opc 0x80",
    ] {
        if check_trace(&(clean.clone() + bad)).is_ok() {
            return Err(format!("C9 accepted {bad}"));
        }
    }
    println!("PASS [C9] clean trace accepted, synthetic pci_nvme_write, flush, DSM and wrong opcodes rejected");
    Ok(())
}
