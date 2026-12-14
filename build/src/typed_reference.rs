// Independent byte oracle. These fixture expectations use ordinary host
// arithmetic, with no IR, emitter, kernel descriptor or guest verdict input.
pub const SHORT: [[usize; 3]; 3] = [[0,1,5],[7,13,4095],[1,3,5]];
pub const PAIRS: [(i64,i64);5] = [(2,1),(-1,1),(3,1),(2,-1),(2,3)];

pub fn layout(g:usize,r:usize) -> Option<(usize,usize)> {
    if g>=10 {return shape(g,r);}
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
    if g>=10 {return ctrl_scalar(g);}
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
    if g>=10 {return ctrl_page(g,r,committed);}
    let (width,cap)=layout(g,r).unwrap();
    let short=g<3 && r>=16;
    let n=if short {SHORT[g][r-16]} else {cap};
    let mut bytes=vec![if short && !committed {0xaa} else {0};4096];
    for i in 0..n {
        bytes[i*width..(i+1)*width].copy_from_slice(&value(g,r,i).to_le_bytes()[..width]);
    }
    bytes
}

// Independent control fixtures. Generate input columns and derive the
// output by sorting original row numbers with the host standard library.
pub fn rows(g:usize)->usize {
    match g {10..=12=>3,13|14=>5,15..=17=>4096,18..=20=>g-18,_=>unreachable!()}
}
pub fn shape(g:usize,r:usize)->Option<(usize,usize)> {
    let n=rows(g);
    if g<=12 {return matches!(r,0|16).then_some((8,n));}
    let (key,tag,data)=match g {
        14=>(8,8,8), 15=>(4,8,4),16=>(8,4,4),17=>(4,4,8),_=>(4,4,1)
    };
    let out=if g>=18 {5} else {n};
    match r {
        0=>Some((key,n)),1=>Some((data,n)),2 if g>=18=>Some((1,n)),
        16=>Some((key,out)),17=>Some((tag,out)),18=>Some((data,out)),_=>None
    }
}
pub fn sample(g:usize,r:usize,i:usize)->i64 {
    if g<=12 {return [(g-8) as i64,11,22][i];}
    if r==2 {return 1;}
    if r==1 {
        return match g {14|17=>i64::MIN+97*i as i64,15|16=>0xff00_0000+i as i64,_=>211-23*i as i64};
    }
    match g {
        13=>[0xffff_ffff,1,0x8000_0000,0,0x7fff_ffff][i],
        14=>[i64::MAX,0,i64::MIN,1,-1][i],
        15=>0x8000_0000,16=>4095-i as i64,17=>(i%37) as i64,
        _=>[9,2][i],
    }
}
pub fn ctrl_scalar(g:usize)->[u64;512] {
    let mut s=[0;512];
    for r in 0..32 {
        if shape(g,r).is_some() {s[34+r]=rows(g) as u64;}
    }
    if g<=12 {
        let rest=u64::from(g==12);
        s[..7].copy_from_slice(&[100+rest,rest,rest,1,2,if g==10 {22} else {(g-8) as u64},100+rest]);
    } else if g>=18 {
        s[2..5].fill(rows(g) as u64);
    }
    s
}
pub fn ctrl_page(g:usize,r:usize,collected:bool)->Vec<u8> {
    let (w,cap)=shape(g,r).unwrap();
    let n=rows(g);
    let mut out=vec![0u8;(w*cap).div_ceil(4096).max(1)*4096];
    if r>=16 && g>=18 && !collected {out[..w*cap].fill(0xaa);}
    let mut order:Vec<usize>=(0..n).collect();
    if g>=13 && r>=16 {order.sort_by_key(|&i|sample(g,0,i));}
    for (j,&i) in order.iter().enumerate() {
        let v=match r {
            16 if g<=12=>[[2,2,1],[3,2,1],[4,3,2]][g-10][j],
            16=>sample(g,0,i),17=>i as i64,18=>sample(g,1,i),
            _=>sample(g,r,i),
        };
        out[j*w..(j+1)*w].copy_from_slice(&v.to_le_bytes()[..w]);
    }
    out
}
