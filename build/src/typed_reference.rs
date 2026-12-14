// Independent byte oracle. These fixture expectations use ordinary host
// arithmetic, with no IR, emitter, kernel descriptor or guest verdict input.
pub const SHORT: [[usize; 3]; 3] = [[0,1,5],[7,13,4095],[1,3,5]];
pub const PAIRS: [(i64,i64);5] = [(2,1),(-1,1),(3,1),(2,-1),(2,3)];

pub fn layout(g:usize,r:usize) -> Option<(usize,usize)> {
    if g<3 {
        let w=if g==2 {4} else {1};
        return match r {
            0..=2=>Some((w,SHORT[g][r])),
            3=>Some((1,4096)),
            16..=18=>Some((w,4096/w)),
            _=>None,
        };
    }
    match r {
        0|2|25|27=>Some((8,5)),
        1|4=>Some((4,5)),
        3|28=>Some((1,257)),
        24|29=>Some((4,2)),
        26=>Some((8,2)),
        30=>Some((1,5)),
        31=>Some((1,3)),
        _=>None,
    }
}

pub fn scalar(g:usize) -> [u64;512] {
    let mut s=[0;512];
    for r in 0..32 {
        if let Some((_,n))=layout(g,r) {s[34+r]=n as u64;}
    }
    if g<3 {
        for i in 0..3 {
            s[2+i]=SHORT[g][i] as u64;
            s[34+16+i]=s[2+i];
        }
    } else if g<5 {
        s[2+31]=129;
    } else {
        let (a,b)=PAIRS[g-5];
        s[2]=a as u64; s[3]=b as u64; s[4]=511;
        s[5]=if a==2 {252} else {0};
        s[0]=s[5];
    }
    s
}

pub fn value(g:usize,r:usize,i:usize) -> u64 {
    if g<3 {
        if r==3 {return 1;}
        return if g==2 {0x8000_0000+i as u64} else {i as u8 as u64};
    }
    match r {
        0=>[0,u64::MAX,2,1,0][i],
        1|2=>1,
        3=>(250+i) as u8 as u64,
        4=>[0,0xffff_ffff,2,1,0][i],
        _ if g<5=>match r {
            24|26=>[1,0][i],
            25=>[0xffff_ffff,u64::MAX,u64::MAX,0xffff_ffff,0][i],
            27=>[u64::MAX,u64::MAX,u64::MAX,u64::MAX,0][i],
            28=>(250+i+129) as u8 as u64,
            29=>[2,1][i],
            30=>[123,0,125,124,123][i],
            _=>0,
        },
        31=>match g {
            5=>[250,255,251][i],
            6|7=>[250,251,252][i],
            _=>[250,251,255][i],
        },
        _=>0,
    }
}

pub fn page(g:usize,r:usize,committed:bool) -> Vec<u8> {
    let (width,cap)=layout(g,r).unwrap();
    let short=g<3 && r>=16;
    let n=if short {SHORT[g][r-16]} else {cap};
    let mut bytes=vec![if short && !committed {0xaa} else {0};4096];
    for i in 0..n {
        bytes[i*width..(i+1)*width].copy_from_slice(&value(g,r,i).to_le_bytes()[..width]);
    }
    bytes
}
