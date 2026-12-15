// The grid bounds the editor. A flat compiler input need only fit MAX_SRC.
pub const MAX_LINES: usize = 128;
pub const LINE_W: usize = 192;
pub const MAX_SRC: usize = MAX_LINES * (LINE_W + 1);
pub const MAX_TOKENS: usize = 4096;
pub const MAX_EXPRS: usize = 512;
pub const MAX_ARGS: usize = 512;
pub const MAX_VARS: usize = 256;
pub const MAX_UNDO: usize = 256;
pub const MAX_OPS: usize = 1024;
pub const MAX_STMTS: usize = 512;
pub const MAX_TABLES: usize = 16;
pub const MAX_CARRY: usize = 16;
pub const STMT_WINDOW: usize = 64;
pub const CHUNKS: usize = 8;
pub const BYTES: usize = 4096;
pub const INSNS: usize = 512;
