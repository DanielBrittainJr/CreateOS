// A bounded interpreter for the actual fixture bytes, independent of
// MachInst, the encoder, and the validator decoder. Unsupported forms fail.
mod control_cpu {
    use super::*;
    pub const SC:usize=12288;
    pub fn base(r:usize)->usize {16384+32768*r}
    pub fn put(m:&mut [u8],p:usize,n:usize,x:u64) {
        m[p..p+n].copy_from_slice(&x.to_le_bytes()[..n]);
    }
    pub fn read(m:&[u8],p:usize,n:usize)->u64 {
        let mut t=[0;8];
        t[..n].copy_from_slice(&m[p..p+n]);
        u64::from_le_bytes(t)
    }
    pub fn init(l:&ir3::LayoutV3)->Vec<u8> {
        let mut m=vec![0;base(32)];
        put(&mut m,8192+128,8,SC as u64);
        for r in 0..32 {
            if (l.ro|l.rw)>>r&1==0 {continue;}
            put(&mut m,8192+8*r+if r<16 {0} else {136},8,base(r) as u64);
            put(&mut m,8192+8*r+if r<16 {136} else {264},8,l.cap[r] as u64);
            put(&mut m,SC+272+8*r,8,l.cap[r] as u64);
        }
        m
    }
    pub fn fixture(g:usize)->Vec<u8> {
        let mut m=init(&ctrl_layout(g));
        for r in 0..16 {
            if reference::shape(g,r).is_some() {
                let bytes=reference::ctrl_page(g,r,false);
                m[base(r)..base(r)+bytes.len()].copy_from_slice(&bytes);
            }
        }
        m
    }
    fn test(c:u8,(eq,below,less):(bool,bool,bool))->bool {
        match c&15 {
            2=>below,3=>!below,4=>eq,5=>!eq,12=>less,13=>!less,14=>less||eq,
            15=>!less&&!eq,_=>panic!("condition {c}")
        }
    }
    pub fn run(code:&[u8],m:&mut [u8])->usize {
        let mut r:[u64;16]=std::array::from_fn(|i|0x7070+i as u64);
        r[4]=4088; r[1]=8192;
        let saved=r;
        let mut pc=0;
        let mut flags=(false,false,false);
        macro_rules! take {($n:expr)=>{{let x=read(code,pc,$n); pc+=$n; x}}}
        for count in 1..=10_000_000 {
            let byte=take!(1) as u8;
            if byte==0x0f {
                let op=take!(1) as u8;
                if op==11 {
                    assert_eq!(pc,code.len());
                    for i in [1,2,3,4,5,6,7,12,13,14,15] {assert_eq!(r[i],saved[i]);}
                    return count;
                }
                assert!((0x80..=0x8f).contains(&op));
                let d=take!(4) as i32;
                if test(op,flags) {pc=pc.checked_add_signed(d as isize).unwrap();}
                continue;
            }
            if byte==0x90 {continue;}
            if byte==0xe9 || byte==0xeb || (0x70..=0x7f).contains(&byte) {
                let d=if byte==0xe9 {take!(4) as i32} else {take!(1) as i8 as i32};
                if byte>=0xe9 || test(byte,flags) {pc=pc.checked_add_signed(d as isize).unwrap();}
                continue;
            }
            assert!((0x40..0x50).contains(&byte),"prefix at {}",pc-1);
            let rex=byte as usize;
            let mut op=take!(1) as usize;
            if (0xb8..=0xbf).contains(&op) {
                assert!(rex&8!=0);
                r[(op&7)+8*(rex&1)]=take!(8);
                continue;
            }
            if op==15 {op=256+take!(1) as usize;}
            let md=take!(1) as usize;
            let a=((md>>3)&7)+2*(rex&4);
            let b=(md&7)+8*(rex&1);
            if md<192 {
                let start=if md&7==4 {
                    let sib=take!(1) as usize;
                    let x=((sib>>3)&7)+4*(rex&2);
                    assert!(md>=64 || sib&7!=5);
                    r[(sib&7)+8*(rex&1)]+if x==4 {0} else {r[x]<<(sib>>6)}
                } else {
                    assert!(md>=64 || md&7!=5);
                    r[b]
                };
                let disp=match md>>6 {0=>0,1=>take!(1) as i8 as i32,_=>take!(4) as i32};
                let p=(start as usize).checked_add_signed(disp as isize).unwrap();
                let w=if matches!(op,0x88|0x1b6) {1} else if rex&8!=0 {8} else {4};
                match op {
                    0x88|0x89=>put(m,p,w,r[a]),0x8b|0x1b6=>r[a]=read(m,p,w),
                    _=>panic!("memory form {op:x}")
                }
                continue;
            }
            if (0x140..=0x14f).contains(&op) {
                if test(op as u8,flags) {r[a]=r[b];}
                continue;
            }
            if op==0x89 {r[b]=r[a];continue;}
            if op==0xc1 {
                let bits=take!(1)&63;
                r[b]=match a {4=>r[b]<<bits,5=>r[b]>>bits,_=>panic!("shift {a}")};
                continue;
            }
            let x=r[b];
            let y=if op==0x83 {
                op=1+8*a;
                take!(1) as i8 as u64
            } else {r[a]};
            if op==0x39 {
                flags=if rex&8!=0 {(x==y,x<y,(x as i64)<(y as i64))}
                    else {let (x,y)=(x as u32,y as u32);(x==y,x<y,(x as i32)<(y as i32))};
                continue;
            }
            assert!(rex&8!=0);
            let z=match op {
                1=>x.wrapping_add(y),0x29=>x.wrapping_sub(y),0x31=>x^y,
                _=>panic!("register form {op:x} at {pc}")
            };
            r[b]=z;
            flags=match op {
                1=>(z==0,z<x,(x as i64 as i128)+(y as i64 as i128)<0),
                0x29=>(z==0,x<y,(x as i64)<(y as i64)),
                _=>(z==0,false,(z as i64)<0)
            };
        }
        panic!("instruction bound")
    }
}

// The host test compares *effects*, never a difference of hashes. All
// changes below are made on independent Vec copies of the packed bytes.
fn anchors(code:&[u8],pattern:&[u8],count:usize)->Vec<usize> {
    let pcs:Vec<_>=code.windows(pattern.len()).enumerate()
        .filter_map(|(i,x)|(x==pattern).then_some(i)).collect();
    assert_eq!(pcs.len(),count,"anchor {pattern:x?}");
    pcs
}
fn checked_image(g:usize)->(Vec<u8>,Vec<u8>) {
    use control_cpu::*;
    let p=ctrl_program(g);
    let c=sem3::pack_chunk_v3(&ctrl_layout(g),&p).unwrap();
    let code=c.as_bytes();
    assert!(validator_v2::validate_block_v2(code,512).is_ok());
    let mut m=fixture(g);
    let count=run(code,&mut m);
    for (k,x) in reference::ctrl_scalar(g).iter().enumerate() {
        assert_eq!(read(&m,SC+8*k,8),*x,"scalar word {k} group {g}");
    }
    for r in 0..32 {
        if reference::shape(g,r).is_some() {
            let page=reference::ctrl_page(g,r,false);
            assert!(m[base(r)..base(r)+page.len()]==page,"decoded group={g} r={r}");
        }
    }
    println!("{} positive_case group={g} reference_check modeled instructions={count}",if g<13 {"M23"} else {"M24"});
    (code.to_vec(),m)
}
fn displacement(b:&mut [u8],at:usize,dst:usize) {
    let rel=(dst as i32)-(at as i32+4);
    b[at..at+4].copy_from_slice(&rel.to_le_bytes());
}
fn order_case(code:&[u8],a:usize)->Vec<u8> {
    // Swap the tests. Keep A for fuel and D for the condition. Insert one
    // jump around the flag block and relocate both exits and the back edge.
    let mut v=code.to_vec();
    assert_eq!(&code[a..a+3],&[0x49,0x8b,0x87]);
    assert_eq!(&code[a+11..a+13],&[15,0x84]);
    assert_eq!(&code[a+17..a+22],&[0x48,0x8b,0x44,0x24,80]);
    assert_eq!(&code[a+26..a+28],&[15,0x85]);
    let exit=a+17+control_cpu::read(code,a+13,4) as usize;
    assert_eq!(code[exit-5],0xe9);
    v[a..a+15].copy_from_slice(&code[a+17..a+32]);
    v[a+10]=0x84;
    v[a+15..a+32].copy_from_slice(&code[a..a+17]);
    v[a+17]=0x97;
    v[a+24]=0xfa;
    v.splice(a+32..a+32,[0xe9,0,0,0,0]);
    displacement(&mut v,a+11,a+37);
    displacement(&mut v,a+28,exit+5);
    displacement(&mut v,a+33,a+37+10+7+5);
    displacement(&mut v,exit+1,a);
    v
}
fn m23_cases() {
    use control_cpu::*;
    let (code,clean)=checked_image(11);
    let init=anchors(&code,&[0x48,0xb8,3,0,0,0,0,0,0,0,0x48,0x89,0x44,0x24,80],1)[0];
    let stores=anchors(&code,&[0x49,0x89,0x87,8,0,0,0],2);
    let (plus,full)=checked_image(12);
    assert_eq!(code,plus);
    assert_eq!(checked_image(10).0,code);
    let mut clear=code.clone();
    // Turn the second zero-condition exit into a clear before post-loop work.
    let lit=stores[1]-10;
    assert_eq!(&code[lit-21..lit-19],&[15,0x84]);
    displacement(&mut clear,lit-19,lit);
    clear[lit+2]=0;
    let mut extra=code.clone();
    extra[init+2]=4;
    for (kind,b,g,positive,want,post) in [
        ("order",order_case(&code,init+15),11,&clean,1,100),
        ("sticky",clear,12,&full,0,101),
        ("off_by_one",extra,12,&full,0,100),
    ] {
        assert!(validator_v2::validate_block_v2(&b,512).is_ok());
        let mut m=fixture(g);
        run(&b,&mut m);
        assert_eq!(read(&m,SC+8,8),want);
        assert_ne!(read(positive,SC+8,8),want);
        assert_eq!(read(&m,SC,8),post);
        if kind=="sticky" {assert_eq!(m[base(16)..base(16)+24],positive[base(16)..base(16)+24]);}
        println!("M23 negative_case {kind} group={g} flag={want} post={post} expected_rejection");
    }
    let p=ctrl_program(11);
    // Each body has two individual clamps and a two-index swap. Check
    // every conditional move in both bodies after relocation.
    let mut hits=0;
    for k in init..code.len()-4 {
        if code[k..k+3]==[0x4c,15,0x43] && matches!(code[k+3],0xc3|0xcb) {
            let mut bad=code.clone();
            bad[k..k+4].copy_from_slice(&[0x73,0,0x90,0x90]);
            assert!(validator_v2::validate_block_v2(&bad,512).is_ok());
            assert_eq!(sem3::s1_packed(&bad,&p),emit3::Gate::Branch);
            hits+=1;
        }
    }
    assert_eq!(hits,12);
    println!("S1 packed Repeat Load/Store/both Swap indices expected_rejection sites={hits}");
}

fn m24_cases() {
    use control_cpu::*;
    let (u,sorted)=checked_image(13);
    let (equal,identity)=checked_image(15);
    for g in [14,16,17,18,19,20] {checked_image(g);}
    let mut ties=equal.clone();
    let cmp=anchors(&equal,&[0x48,0x39,0xd0],4);
    for site in [cmp[1],cmp[3]] {ties[site+2]=0xc0;}
    let mut narrow=u.clone();
    let cmp=anchors(&u,&[0x48,0x39,0xd0],4);
    for site in [cmp[0],cmp[2]] {narrow[site]=0x40;}
    let mut tags=u.clone();
    let store=anchors(&u,&[0x46,0x89,0x24,0xa7],1)[0];
    tags[store..store+4].fill(0x90);
    let mut data=u.clone();
    for site in anchors(&u,&[0x4d,0x89,0xc0],2) {
        // Byte swaps consist of two five-byte loads and two four-byte stores.
        data[site..site+3].copy_from_slice(&[0xeb,19,0x90]);
    }
    for (kind,b,g,r,positive) in [
        ("tie_break",ties,15,17,&identity),("signed32",narrow,13,16,&sorted),
        ("missing_tag",tags,13,17,&sorted),("unmoved_payload",data,13,18,&sorted)
    ] {
        assert!(validator_v2::validate_block_v2(&b,512).is_ok());
        let mut m=fixture(g);
        run(&b,&mut m);
        let (w,n)=reference::shape(g,r).unwrap();
        let col=|r|base(r)..base(r)+reference::shape(g,r).unwrap().0*n;
        let first=(0..n).find(|i|m[base(r)+i*w..base(r)+(i+1)*w]!=positive[base(r)+i*w..base(r)+(i+1)*w]).unwrap();
        if r!=16 {assert!(m[col(16)]==positive[col(16)]);}
        if r==18 {assert!(m[col(17)]==positive[col(17)]);}
        if kind=="signed32" {assert_eq!(read(&m,base(16),4),0x8000_0000);}
        println!("M24 negative_case {kind} group={g} column={r} first_difference={first} expected_rejection");
    }
}


// Confirm cuts at the slot limit and a true cross-chunk sticky flag.
// Distinct rows exercise both payload omission and the two tag widths.
fn framing_checks() {
    use control_cpu::*;
    let l=ctrl_layout(13);
    let sort=SortBy{key:16,tag:17,payload:Some(18)};
    for invalid in [SortBy{tag:16,..sort},SortBy{payload:Some(17),..sort},
        SortBy{tag:18,payload:None,..sort},SortBy{key:18,payload:None,..sort},
        SortBy{key:0,..sort},SortBy{tag:32,..sort}] {
        assert!(sem3::pack_program_v3(&l,&[Sort(invalid)]).is_none());
    }
    let mut words=vec![0;ir3::WORDS];
    for (r,n) in [(16,6),(17,4),(18,3)] {
        words[ir3::ACTIVE+16..ir3::ACTIVE+19].fill(5);
        words[ir3::ACTIVE+r]=n;
        assert_eq!(ir3::eval_program_v3(&l,&mut words,false,&[Sort(sort)]),None);
    }
    let mut large=l;
    large.cap[16]=4097;
    assert!(sem3::pack_program_v3(&large,&[Sort(sort)]).is_none());
    let wide=vec![Const{dst:5,val:1};513];
    assert!(sem3::pack_program_v3(&l,&[Loop(Repeat{cond_reg:0,fuel:1,body:&wide})]).is_none());
    let mut p=vec![Straight(Const{dst:0,val:1}),Loop(Repeat{cond_reg:0,fuel:0,body:&COUNTDOWN})];
    p.extend(std::iter::repeat(Sort(sort)).take(35));
    p.push(Straight(Const{dst:4,val:177}));
    p.push(Straight(ExportScalar{src:4}));
    let images=sem3::pack_program_v3(&l,&p).unwrap();
    assert_eq!(images.count,8);
    let mut m=init(&l);
    words.fill(0);
    for r in 0..32 {words[ir3::ACTIVE+r]=l.cap[r] as i64;}
    for i in 0..5 {
        for (r,w,src) in [(16,4,0),(18,1,1)] {
            let x=reference::sample(13,src,i);
            words[r*4096+i]=x;
            put(&mut m,base(r)+w*i,w,x as u64);
        }
    }
    let mut next=0;
    let mut sticky=false;
    for k in 0..images.count {
        let chunk=images.chunks[k].as_ref().unwrap();
        let end=images.cuts[k+1];
        assert!(end>next && images.cuts[k]==next && chunk.count()<=512);
        let bytes=chunk.as_bytes();
        assert!(bytes.len()<=4096 && validator_v2::validate_block_v2(bytes,512).is_ok());
        assert_eq!(sem3::s1_packed(bytes,&p[next..end]),emit3::Gate::Pass);
        run(bytes,&mut m);
        sticky=ir3::eval_program_v3(&l,&mut words,sticky,&p[next..end]).unwrap();
        assert!(sticky);
        assert_eq!(read(&m,SC+8,8),1);
        assert_eq!(read(&m,SC,8),words[ir3::EXPORT] as u64);
        for i in 0..32 {
            assert_eq!(read(&m,SC+16+8*i,8),words[ir3::REG+i] as u64);
            assert_eq!(read(&m,SC+272+8*i,8),words[ir3::ACTIVE+i] as u64);
        }
        for (r,w) in [(16,4),(17,4),(18,1)] {
            for i in 0..5 {assert_eq!(read(&m,base(r)+w*i,w),words[4096*r+i] as u64);}
        }
        next=end;
    }
    assert_eq!(next,p.len());
    assert_eq!(read(&m,SC,8),177);
    p.extend([Sort(sort);6]);
    assert!(sem3::pack_program_v3(&l,&p).is_none());
    println!("reference_check packed cuts={:?} eight frames sticky export=177, ninth slot and invalid shapes expected_rejection",images.cuts);
    // Test the indexed vector families within a real repeated body.
    let l=ctrl_layout(15);
    let indexed=[Gather{dst:18,table:16,idx:0},Scatter{dst:16,idx:0,val:Col(1)},
        ScatterCombine{dst:16,idx:0,val:Col(1),op:RedOp::MinS},
        ScatterAddImm{dst:16,idx:0,imm:1},ScatterFetchAdd{dst:16,idx:0,val:Col(1),prev_dst:17},
        ScatterFetchAddImm{dst:16,idx:0,imm:1,prev_dst:17}];
    for o in indexed {
        let body=[o];
        let program=[Straight(Const{dst:0,val:1}),Loop(Repeat{cond_reg:0,fuel:1,body:&body}),Sort(sort)];
        let c=sem3::pack_chunk_v3(&l,&program).unwrap();
        let mut offset=0;
        let mut sites=0;
        for j in 0..c.count() {
            let line=c.instruction(j).unwrap();
            if line==[0x4c,15,0x43,0xcb] {
                let mut bad=c.as_bytes().to_vec();
                bad[offset..offset+4].copy_from_slice(&[0xeb,0,0x90,0x90]);
                assert!(validator_v2::validate_block_v2(&bad,512).is_ok());
                assert_eq!(sem3::s1_packed(&bad,&program),emit3::Gate::Branch);
                sites+=1;
            }
            offset+=line.len();
        }
        assert!(sites>=2);
    }
    println!("S1 packed Gather and five Scatter forms within Repeat and SortBy expected_rejection");
}
fn control_checks() {
    m23_cases();
    m24_cases();
    framing_checks();
}
