// Host-only program descriptions. The mixed image contains only literal
// machine bytes, checked against fresh verified packing in the host test.
extern crate block_emit_v3_sem as sem3;
use ir3::{Statement,Statement::*,Repeat,SortBy};

const COUNTDOWN:[OpV3;4]=[
    ScalarLoad{dst:3,region:16,idx_reg:1},
    ScalarStore{region:16,idx_reg:1,val_reg:0},
    Swap{region:16,idx_a_reg:1,idx_b_reg:2},
    SetBinImm{dst:0,a:0,imm:1,op:BinOpV1::Sub},
];
fn ctrl_program(g:usize)->Vec<Statement<'static>> {
    if g<=12 {
        return vec![
            Straight(Copy{dst:16,src:0}),Straight(ScalarLoad{dst:0,region:16,idx_reg:31}),
            Straight(Const{dst:1,val:1}),Straight(Const{dst:2,val:2}),
            Loop(Repeat{cond_reg:0,fuel:3,body:&COUNTDOWN}),
            // A clean zero-pass loop may not erase the first loop's flag.
            Loop(Repeat{cond_reg:31,fuel:0,body:&COUNTDOWN}),
            Straight(SetBinImm{dst:4,a:0,imm:100,op:BinOpV1::Add}),
            Straight(ExportScalar{src:4}),
        ];
    }
    let mut p=Vec::new();
    if g>=18 {
        for i in 0..3 {
            p.push(Straight(Fill{dst:16+i,val:Imm(0xaaaa_aaaa)}));
            p.push(Straight(Compact{dst:16+i,src:u8::from(i==2),mask:2,dst_len_reg:i}));
        }
    } else {
        p.extend([Straight(Copy{dst:16,src:0}),Straight(Fill{dst:17,val:Imm(-1)}),Straight(Copy{dst:18,src:1})]);
    }
    p.push(Sort(SortBy{key:16,tag:17,payload:Some(18)}));
    p
}
fn ctrl_layout(g:usize)->ir3::LayoutV3 {
    let mut l=ir3::LayoutV3{elem:[I64;32],cap:[0;32],ro:0,rw:0};
    for r in 0..32 {
        if let Some((w,n))=reference::shape(g,r) {
            l.elem[r]=match w {8=>I64,4=>U32,1=>U8,_=>unreachable!()};
            l.cap[r]=n as u16;
            if r<16 {l.ro|=1<<r;} else {l.rw|=1<<r;}
        }
    }
    l
}
fn run_ctrl(g:usize)->Vec<u8> {
    let l=ctrl_layout(g);
    let p=ctrl_program(g);
    let v=sem3::pack_program_v3(&l,&p).expect("pack control program");
    assert_eq!(v.count,1);
    let c=v.chunks[0].as_ref().unwrap();
    let code=c.as_bytes();
    assert!(validator_v2::validate_block_v2(code,512).is_ok());
    assert_eq!(sem3::s1_packed(code,&p),emit3::Gate::Pass);
    let mut m=vec![0;ir3::WORDS];
    for r in 0..32 {
        m[ir3::ACTIVE+r]=l.cap[r] as i64;
        if r<16 {
            for i in 0..l.cap[r] as usize {m[4096*r+i]=reference::sample(g,r,i);}
        }
    }
    let flag=ir3::eval_program_v3(&l,&mut m,false,&p).unwrap();
    let s=reference::ctrl_scalar(g);
    assert_eq!(flag as u64,s[1]);
    assert_eq!(m[ir3::EXPORT] as u64,s[0]);
    for r in 0..32 {
        assert_eq!(m[ir3::REG+r] as u64,s[2+r]);
        assert_eq!(m[ir3::ACTIVE+r] as u64,s[34+r]);
        let Some((w,cap))=reference::shape(g,r) else {continue;};
        let expected=reference::ctrl_page(g,r,false);
        let mut page=vec![0;expected.len()];
        for i in 0..cap {
            page[i*w..(i+1)*w].copy_from_slice(&m[4096*r+i].to_le_bytes()[..w]);
        }
        assert!(page==expected,"reference_check group {g} region {r}");
        page[reference::rows(g)*w..].fill(0);
        assert!(page==reference::ctrl_page(g,r,true));
    }
    println!("{} group={g} n={} eval_v3 reference_check scalar={} flag={} insns={} bytes={}",
        if g<13 {"R2"} else {"So3"},reference::rows(g),s[0],s[1],c.count(),code.len());
    code.to_vec()
}
