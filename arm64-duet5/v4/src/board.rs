// Firmware adds /firmware/coreboot and /reserved-memory/ramoops at handoff.
// Only the observed Homestar board, SKU, and persistent log layout are supported.
#[derive(Default, Clone, Copy)]
pub struct Board {
    pub homestar: bool,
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
            if tag == 1 && k == b"compatible" {
                info.homestar = v.starts_with(b"google,homestar\0");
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
            return Some(info);
        } else if token != 4 {
            return None;
        }
    }
    None
}
