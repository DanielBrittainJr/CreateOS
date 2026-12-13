//! Deadlines and frame ordering shared by the SVC dispatcher and panel tests.
pub trait Clock {
    fn time(&self) -> u64;
    fn irqs(&self) -> u64;
    fn edge(&self) -> u32;
    fn line(&self) -> u32;
    fn relax(&mut self);
}
#[derive(Default)]
pub struct Stream {
    pub n: u64,
    pub pending: bool,
    pub lost: bool,
    pub timeout: bool,
    pub late: u64,
    pub missed: u64,
    pub line: u32,
    pub start: u64,
    pub irq0: u64,
    pub edge: u32,
    pub stamp: u64,
    pub min: u64,
    pub max: u64,
    pub total: u64,
    pub span: u64,
    pub delivered: u64,
    irq: u64,
    heartbeat: u64,
    hz: u64,
    virt: bool,
}
impl Stream {
    pub fn new(c: &impl Clock, hz: u64, virt: bool) -> Self {
        let now = c.time();
        let irq = c.irqs();
        Stream {
            start: now,
            irq0: irq,
            edge: c.edge(),
            stamp: now,
            min: u64::MAX,
            irq,
            heartbeat: now,
            hz,
            virt,
            ..Self::default()
        }
    }
    pub fn may_present(&self, n: u64) -> bool {
        !self.timeout && !self.lost && self.pending && n == self.n + 1 && n <= 360
    }
    pub fn wait(&mut self, c: &mut impl Clock, n: u64) -> bool {
        if self.pending || self.timeout || self.lost || n != self.n + 1 || n > 360 {
            return false;
        }
        let mut since = self.stamp;
        loop {
            let now = c.time();
            let irqs = c.irqs();
            if irqs != self.irq {
                self.irq = irqs;
                self.heartbeat = now
            }
            if now.wrapping_sub(self.heartbeat) > self.hz * 60 / 1000 {
                self.lost = true;
                return false;
            }
            if now.wrapping_sub(since) > self.hz * 80 / 1000
                || now.wrapping_sub(self.start) > self.hz * 675 / 100
            {
                self.timeout = true;
                return false;
            }
            if self.virt {
                if now.wrapping_sub(self.start) >= n * self.hz / 60 {
                    break;
                }
            } else {
                let next = c.edge();
                let d = next.wrapping_sub(self.edge);
                if d != 0 {
                    self.edge = next;
                    since = now;
                    if d > 8 {
                        self.missed += d as u64;
                        self.timeout = true;
                        return false;
                    }
                    self.missed += d as u64 - 1;
                    if c.line() <= 200 && c.edge() == next {
                        break;
                    }
                    self.missed += 1;
                }
            }
            c.relax();
        }
        self.stamp = c.time();
        self.pending = true;
        true
    }
    pub fn complete(&mut self, c: &impl Clock, begin: u64, end: u64) {
        let d = end.wrapping_sub(begin);
        self.min = self.min.min(d);
        self.max = self.max.max(d);
        self.total = self.total.saturating_add(d);
        let line = c.line();
        self.line = self.line.max(line);
        if (!self.virt
            && (line > 400
                || c.edge() != self.edge
                || end.wrapping_sub(self.stamp) >= self.hz / 200))
            || (self.virt && end.wrapping_sub(self.start) >= (self.n + 2) * self.hz / 60)
        {
            self.late += 1
        }
        self.delivered = c.irqs().wrapping_sub(self.irq0);
        self.span = end.wrapping_sub(self.start);
        self.pending = false;
        self.n += 1;
    }
    pub fn ok(&self) -> bool {
        self.n == 360
            && !self.pending
            && !self.lost
            && !self.timeout
            && self.missed == 0
            && self.late == 0
            && self.min > 0
            && self.span >= self.hz * 58 / 10
            && self.span <= self.hz * 625 / 100
            && self.delivered.abs_diff(self.span * 100 / self.hz) <= 2
    }
}
// Accept only a precise permission fault on the intended address and access type.
// FSC 0x0d..0x0f are permission faults at L1/L2/L3. FAR is meaningless for sysreg traps.
pub fn expected(kind: usize, ec: u64, iss: u64, far: u64, target: u64, elr: u64) -> bool {
    let permission = (13..=15).contains(&(iss & 63)) && iss & (1 << 10) == 0 && far == target;
    match kind {
        0 | 1 => ec == 0x24 && permission && ((iss >> 6) & 1) == kind as u64,
        2 => ec == 0x20 && permission && elr == target,
        3 => ec == 0 || ec == 0x18,
        _ => false,
    }
}
