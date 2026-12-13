// Firmware adds /firmware/coreboot and /reserved-memory/ramoops at handoff.
// Only the observed Homestar board, SKU, and persistent log layout are supported.
#[derive(Default, Clone, Copy)]
pub struct Board {
    pub homestar: bool,
    pub psci_is_hvc: Option<bool>,
    pub topology: Option<Topology>,
    pub gic: Option<Gic>,
    pub board5: bool,
    pub sku0: bool,
    pub cb: bool,
    pub log_area: bool,
    pub bridge: bool,
    pub oled: bool,
    pub enable12: bool,
    pub supply67: bool,
    pub nodes: usize,
}
impl Board {
    pub fn telemetry(&self) -> bool {
        self.homestar && self.board5 && self.sku0 && self.cb && self.log_area
    }
    pub fn display(&self) -> bool {
        self.telemetry() && self.bridge && self.oled && self.enable12 && self.supply67
    }
}
fn word(b: &[u8], i: usize) -> Option<usize> {
    let s = b.get(i..i.checked_add(4)?)?;
    Some(u32::from_be_bytes([s[0], s[1], s[2], s[3]]) as usize)
}
fn name(b: &[u8], p: usize) -> Option<&[u8]> {
    let s = b.get(p..)?;
    Some(&s[..s.iter().position(|&c| c == 0)?])
}
fn aligned(n: usize) -> Option<usize> {
    Some(n.checked_add(3)? & !3)
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Gic {
    pub d: usize,
    pub r: usize,
    pub len: usize,
    pub intid: u32,
    pub qemu: bool,
}

#[derive(Default)]
struct Description<'a> {
    reg: Option<&'a [u8]>,
    interrupts: Option<&'a [u8]>,
    root_parent: Option<usize>,
    timer_parent: Option<usize>,
    handle: Option<usize>,
    qemu: bool,
    virt_node: bool,
    gic_ok: bool,
    timer_ok: bool,
    cells: bool,
    controller: bool,
    seen_gic: bool,
    seen_timer: bool,
    invalid: bool,
}
impl Description<'_> {
    fn checked(self, homestar: bool) -> Option<Gic> {
        if self.invalid
            || self.qemu == homestar
            || self.virt_node != self.qemu
            || !self.gic_ok
            || !self.timer_ok
            || !self.cells
            || !self.controller
            || self.handle? == 0
            || self.timer_parent.or(self.root_parent)? != self.handle?
        {
            return None;
        }
        let reg = self.reg?;
        let irq = self.interrupts?;
        if reg.len() != 32 || irq.len() != 48 {
            return None;
        }
        for i in [0, 8, 16, 24] {
            if word(reg, i)? != 0 {
                return None;
            }
        }
        let d = word(reg, 4)?;
        let r = word(reg, 20)?;
        let len = word(reg, 28)?;
        let (distributor, redistributor, span, ppis, flags) = if self.qemu {
            (0x08000000, 0x080a0000, 0xf60000, [13, 14, 11, 10], 4)
        } else {
            (0x17a00000, 0x17a60000, 0x100000, [1, 2, 3, 0], 8)
        };
        if word(reg, 12)? != 0x10000 || (d, r, len) != (distributor, redistributor, span) {
            return None;
        }
        // Secure physical, non-secure physical, virtual, hypervisor.
        for (i, expected) in ppis.iter().enumerate() {
            if word(irq, i * 12)? != 1
                || word(irq, i * 12 + 4)? != *expected
                || word(irq, i * 12 + 8)? != flags
            {
                return None;
            }
        }
        let intid = 16 + word(irq, 16)? as u32;
        Some(Gic {
            d,
            r,
            len,
            intid,
            qemu: self.qemu,
        })
    }
}
pub fn inspect(b: &[u8]) -> Option<Board> {
    if word(b, 0)? != 0xd00dfeed || word(b, 4)? != b.len() || b.len() > 0x200000 {
        return None;
    }
    let i = word(b, 8)?;
    let j = word(b, 12)?;
    let strings = b.get(j..j.checked_add(word(b, 32)?)?)?;
    // Depthcharge dt_flatten records structure_size BEFORE appending TokenEnd.
    // dtc includes TokenEnd in this size. Accept only the exact extra trailing word.
    let mut end = i.checked_add(word(b, 36)?)?;
    if end.checked_add(4)? == j && word(b, end)? == 9 {
        end = j;
    }
    if end > j || i < 40 || i & 3 != 0 {
        return None;
    }
    let s = b.get(i..end)?;
    let mut cursor = 0;
    let mut stack = [0u8; 32];
    let mut level = 0usize;
    let mut info = Board::default();
    let mut log_flags = 0;
    let mut panel_supply = 0;
    let mut supply_id = 0;
    let mut enable_ctl = 0;
    let mut supply_ctl = 0;
    let mut gpio_ctl = 0;
    let mut active = false;
    let mut cpus = Cpus::default();
    let mut desc = Description::default();
    while cursor < s.len() {
        let token = word(s, cursor)?;
        cursor += 4;
        if token == 1 {
            let n = name(s, cursor)?;
            cursor = aligned(cursor + n.len() + 1)?;
            let parent = if level > 0 { stack[level - 1] } else { 0 };
            let tag = if level == 0 {
                if !n.is_empty() || info.nodes != 0 {
                    return None;
                }
                1
            } else if parent == 1 && n == b"psci" {
                cpus.invalid |= cpus.psci;
                cpus.psci = true;
                16
            } else if parent == 1 && n == b"cpus" {
                cpus.invalid |= cpus.seen;
                cpus.seen = true;
                17
            } else if parent == 17 && n.starts_with(b"cpu@") {
                if let (Some(slot), Some(id)) = (cpus.nodes.get_mut(cpus.n), unit_addr(&n[4..])) {
                    slot.unit = id;
                    cpus.n += 1;
                } else {
                    cpus.invalid = true;
                }
                18
            } else if parent == 1 && n == b"firmware" {
                2
            } else if parent == 2 && n == b"coreboot" {
                3
            } else if parent == 1 && n == b"reserved-memory" {
                4
            } else if parent == 4 && n == b"ramoops" {
                5
            } else if parent == 1 && n == b"soc@0" {
                6
            } else if parent == 6 && n == b"geniqup@8c0000" {
                7
            } else if parent == 7 && n == b"i2c@888000" {
                8
            } else if parent == 8 && n == b"bridge@8" {
                9
            } else if parent == 9 && n == b"aux-bus" {
                10
            } else if parent == 10 && n == b"panel" {
                11
            } else if parent == 1 && n == b"pp3300-dx-edp-regulator" {
                12
            } else if parent == 6 && n == b"pinctrl@3500000" {
                13
            } else if (parent == 6 && n == b"interrupt-controller@17a00000")
                || (parent == 1 && n == b"intc@8000000")
            {
                if desc.seen_gic {
                    return None;
                }
                desc.seen_gic = true;
                desc.virt_node = parent == 1;
                14
            } else if parent == 1 && n == b"timer" {
                if desc.seen_timer {
                    return None;
                }
                desc.seen_timer = true;
                15
            } else {
                0
            };
            *stack.get_mut(level)? = tag;
            level += 1;
            info.nodes += 1;
        } else if token == 2 {
            level = level.checked_sub(1)?;
        } else if token == 3 {
            if level == 0 {
                return None;
            }
            let size = word(s, cursor)?;
            let k = name(strings, word(s, cursor + 4)?)?;
            cursor += 8;
            let v = s.get(cursor..cursor.checked_add(size)?)?;
            cursor = aligned(cursor + size)?;
            let tag = stack[level - 1];
            if tag >= 16 && cpus.prop(tag, k, v).is_none() {
                cpus.invalid = true
            }
            if tag == 1 && k == b"compatible" {
                desc.qemu = v == b"linux,dummy-virt\0";
                info.homestar = v.starts_with(b"google,homestar\0");
            }
            if tag == 1 && k == b"interrupt-parent" {
                if size != 4 || desc.root_parent.replace(word(v, 0)?).is_some() {
                    return None;
                }
            }
            if (tag == 14 || tag == 15) && k == b"status" && v != b"okay\0" && v != b"ok\0" {
                desc.invalid = true;
            }
            if tag == 14 {
                match k {
                    b"compatible" => desc.gic_ok = v == b"arm,gic-v3\0",
                    b"#interrupt-cells" => desc.cells = size == 4 && word(v, 0)? == 3,
                    b"interrupt-controller" => desc.controller = size == 0,
                    b"phandle" => {
                        if size != 4 || desc.handle.replace(word(v, 0)?).is_some() {
                            return None;
                        }
                    }
                    b"reg" => {
                        if desc.reg.replace(v).is_some() {
                            return None;
                        }
                    }
                    b"#redistributor-regions" => {
                        if size != 4 || word(v, 0)? != 1 {
                            desc.invalid = true
                        }
                    }
                    b"redistributor-stride" => {
                        if size != 8 || word(v, 0)? != 0 || word(v, 4)? != 0x20000 {
                            desc.invalid = true
                        }
                    }
                    _ => {}
                }
            }
            if tag == 15 {
                match k {
                    b"compatible" => desc.timer_ok = v.starts_with(b"arm,armv8-timer\0"),
                    b"interrupts" => {
                        if desc.interrupts.replace(v).is_some() {
                            return None;
                        }
                    }
                    b"interrupts-extended" => desc.invalid = true,
                    b"interrupt-parent" => {
                        if size != 4 || desc.timer_parent.replace(word(v, 0)?).is_some() {
                            return None;
                        }
                    }
                    _ => {}
                }
            }
            if tag == 3 {
                if k == b"board-id" {
                    info.board5 = word(v, 0)? == 5;
                }
                if k == b"sku-id" {
                    info.sku0 = word(v, 0)? == 0;
                }
                if k == b"reg" {
                    info.cb = word(v, 0)? == 0
                        && word(v, 4)? == 0xffec5000
                        && word(v, 8)? == 0
                        && (24..=8192).contains(&word(v, 12)?);
                }
            }
            if tag == 5 {
                if k == b"reg"
                    && word(v, 0)? == 0
                    && word(v, 4)? == 0xffec7000
                    && word(v, 8)? == 0
                    && word(v, 12)? == 0x100000
                {
                    log_flags |= 1;
                }
                if k == b"console-size" && word(v, 0)? == 0x40000 {
                    log_flags |= 2;
                }
                if k == b"ftrace-size" && word(v, 0)? == 0x20000 {
                    log_flags |= 4;
                }
                if k == b"pmsg-size" && word(v, 0)? == 0x20000 {
                    log_flags |= 8;
                }
            }
            if tag == 9 && k == b"compatible" {
                info.bridge = v == b"parade,ps8640\0";
            }
            if tag == 11 {
                if k == b"compatible" {
                    info.oled = v == b"samsung,atna33xc20\0";
                }
                if k == b"power-supply" {
                    panel_supply = word(v, 0)?;
                }
                if k == b"enable-gpios" && word(v, 4)? == 12 && word(v, 8)? == 0 {
                    enable_ctl = word(v, 0)?;
                }
            }
            if tag == 12 {
                if k == b"phandle" {
                    supply_id = word(v, 0)?;
                }
                if k == b"enable-active-high" {
                    active = true;
                }
                if k == b"gpio" && word(v, 4)? == 67 && word(v, 8)? == 0 {
                    supply_ctl = word(v, 0)?;
                }
            }
            if tag == 13 && k == b"phandle" {
                gpio_ctl = word(v, 0)?;
            }
        } else if token == 9 && level == 0 && info.nodes > 0 {
            info.log_area = log_flags == 15;
            info.enable12 = gpio_ctl != 0 && enable_ctl == gpio_ctl;
            info.supply67 = active
                && panel_supply != 0
                && panel_supply == supply_id
                && gpio_ctl != 0
                && supply_ctl == gpio_ctl;
            info.psci_is_hvc = cpus.method;
            info.topology = cpus.checked(info.homestar, desc.qemu);
            info.gic = desc.checked(info.homestar);
            return Some(info);
        } else if token != 4 {
            return None;
        }
    }
    None
}
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct Topology {
    pub ids: [u64; 8],
    pub n: usize,
    pub hvc: bool,
}
#[derive(Default, Copy, Clone)]
struct Cpu<'a> {
    unit: usize,
    reg: Option<&'a [u8]>,
    cap: Option<usize>,
    kind: Option<&'a [u8]>,
    psci: bool,
    cpu: bool,
}
#[derive(Default)]
struct Cpus<'a> {
    seen: bool,
    psci: bool,
    method: Option<bool>,
    version: Option<&'a [u8]>,
    ac: Option<usize>,
    sc: Option<usize>,
    nodes: [Cpu<'a>; 8],
    n: usize,
    invalid: bool,
}
fn unit_addr(s: &[u8]) -> Option<usize> {
    if s.is_empty() || s.len() > 4 {
        return None;
    }
    let mut r = 0;
    for c in s {
        if !c.is_ascii_digit() {
            return None;
        }
        r = r * 16 + (*c - b'0') as usize;
    }
    Some(r)
}
impl<'a> Cpus<'a> {
    fn prop(&mut self, tag: u8, k: &[u8], v: &'a [u8]) -> Option<()> {
        if k == b"status" && v != b"okay\0" && v != b"ok\0" {
            return None;
        }
        let val = || if v.len() == 4 { word(v, 0) } else { None };
        match tag {
            16 => match k {
                b"compatible" if self.version.replace(v).is_some() => return None,
                b"method" => {
                    let h = match v {
                        b"hvc\0" => true,
                        b"smc\0" => false,
                        _ => return None,
                    };
                    if self.method.replace(h).is_some() {
                        return None;
                    }
                }
                _ => {}
            },
            17 => match k {
                b"#address-cells" if self.ac.replace(val()?).is_some() => return None,
                b"#size-cells" if self.sc.replace(val()?).is_some() => return None,
                _ => {}
            },
            18 => {
                let cpu = self.nodes.get_mut(self.n.checked_sub(1)?)?;
                match k {
                    b"reg" if cpu.reg.replace(v).is_some() => return None,
                    b"compatible" if cpu.kind.replace(v).is_some() => return None,
                    b"capacity-dmips-mhz" if cpu.cap.replace(val()?).is_some() => return None,
                    b"enable-method" => {
                        if cpu.psci || v != b"psci\0" {
                            return None;
                        }
                        cpu.psci = true
                    }
                    b"device_type" => {
                        if cpu.cpu || v != b"cpu\0" {
                            return None;
                        }
                        cpu.cpu = true
                    }
                    _ => {}
                }
            }
            _ => {}
        }
        Some(())
    }
    fn checked(&self, hs: bool, virt: bool) -> Option<Topology> {
        if hs == virt
            || self.invalid
            || !self.psci
            || !self.seen
            || self.sc? != 0
            || self.ac? != if hs { 2 } else { 1 }
        {
            return None;
        }
        let hvc = self.method?;
        if hs {
            if hvc || self.n != 8 || self.version? != b"arm,psci-1.0\0" {
                return None;
            }
        } else if !matches!(self.n, 1 | 4 | 8) || !self.version?.starts_with(b"arm,psci-1.0\0") {
            return None;
        }
        let mut t = Topology {
            ids: [0; 8],
            n: self.n,
            hvc,
        };
        let mut seen = 0;
        for c in &self.nodes[..self.n] {
            let r = c.reg?;
            if !c.cpu || (!c.psci && (hs || self.n > 1)) || r.len() != self.ac? * 4 {
                return None;
            }
            let id = if hs {
                if word(r, 0)? != 0 {
                    return None;
                }
                word(r, 4)?
            } else {
                word(r, 0)?
            };
            let slot = if hs { id >> 8 } else { id };
            if slot >= t.n || id != c.unit || (seen >> slot) & 1 != 0 {
                return None;
            }
            if hs {
                if id & 255 != 0
                    || c.kind? != b"qcom,kryo468\0"
                    || c.cap? != if slot < 6 { 0x19f } else { 0x400 }
                {
                    return None;
                }
            } else if c.kind? != b"arm,cortex-a57\0" {
                return None;
            }
            seen |= 1u32 << slot;
            t.ids[slot] = id as u64;
        }
        (seen == (1 << self.n) - 1).then_some(t)
    }
}
