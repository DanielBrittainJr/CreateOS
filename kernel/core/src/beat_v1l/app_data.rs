// Shared schema for the literal image. No host compiler dependencies.
pub struct Case {
    pub name: &'static str,
    pub chunks: &'static [&'static [u8]],
    pub widths: [u8; 32],
    pub lens: [u16; 32],
    pub active: [u16; 32],
    pub ro: usize,
    pub rw: usize,
    pub outputs: usize,
    pub carry: &'static [u8],
    pub scalar: i64,
    pub fuel: bool,
    pub digest: u64,
}
