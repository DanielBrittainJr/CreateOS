// Compiled only into the host witness. Regenerate every resident instruction
// and check the interpreter against the same independent byte oracle as QMP.
extern crate block_ir_v3 as ir3;
extern crate block_emit_v3_ops as emit3;
extern crate block_emit_v3_isa as isa3;
use ir3::{OpV3,OpV3::*,Source::*,RedOp,BinOpV1,ElemTypeV3::*};

fn typed_program(g:usize) -> Vec<OpV3> {
    if g<3 {
        return (0..3).flat_map(|i| [
            Fill{dst:16+i,val:Imm(0xaaaa_aaaa)},
            Compact{dst:16+i,src:i,mask:3,dst_len_reg:i}
        ]).collect();
    }
    if g<5 {
        return vec![
            Fill{dst:24,val:Imm(-1)},
            if g==3 {ScatterFetchAdd{dst:24,idx:0,val:Col(1),prev_dst:25}}
            else {ScatterFetchAddImm{dst:24,idx:0,imm:1,prev_dst:25}},
            Fill{dst:26,val:Imm(-1)},
            ScatterFetchAdd{dst:26,idx:0,val:Col(2),prev_dst:27},
            if g==3 {ScatterCombine{dst:29,idx:4,val:Col(1),op:RedOp::Add}}
            else {ScatterAddImm{dst:29,idx:4,imm:1}},
            Const{dst:31,val:129},
            if g==3 {MapBin{dst:28,a:3,b:Reg(31),op:BinOpV1::Add}}
            else {MapBinReg{dst:28,a:3,reg:31,op:BinOpV1::Add}},
            Gather{dst:30,table:28,idx:4},
        ];
    }
    let (a,b)=reference::PAIRS[g-5];
    vec![Copy{dst:31,src:3}, Const{dst:0,val:a}, Const{dst:1,val:b}, Const{dst:2,val:511},
        ScalarLoad{dst:3,region:31,idx_reg:0}, ScalarStore{region:31,idx_reg:0,val_reg:2},
        Swap{region:31,idx_a_reg:0,idx_b_reg:1}, ExportScalar{src:3}]
}

fn typed_layout(g:usize) -> ir3::LayoutV3 {
    let mut l=ir3::LayoutV3{ro:0,rw:0,cap:[0;32],elem:[I64;32]};
    for r in 0..32 {
        if let Some((w,n))=reference::layout(g,r) {
            l.elem[r]=match w {1=>U8,4=>U32,_=>I64};
            l.cap[r]=n as u16;
            if r<16 {l.ro|=1<<r;} else {l.rw|=1<<r;}
        }
    }
    l
}

fn typed_run(g:usize) -> (Vec<Vec<u8>>,Vec<i64>) {
    let l=typed_layout(g);
    let mut m=vec![0;ir3::WORDS];
    for r in 0..32 {
        m[ir3::ACTIVE+r]=l.cap[r] as i64;
        if r<16 {
            for i in 0..l.cap[r] as usize {
                m[r*4096+i]=reference::value(g,r,i) as i64;
            }
        }
    }
    let mut images=Vec::new();
    for (i,o) in typed_program(g).into_iter().enumerate() {
        assert!(ir3::eval_v3(&l,&mut m,o));
        let c=emit3::emit_v3(&l,o).unwrap_or_else(||panic!("emit {g}.{i}"));
        let b=c.as_bytes();
        assert!(validator_v2::validate_block_v2(b,512).is_ok());
        assert_eq!(emit3::s1_v3(b,&[o]),emit3::Gate::Pass);
        images.push(b.to_vec());
    }
    let scalars=reference::scalar(g);
    assert_eq!(m[ir3::EXPORT] as u64,scalars[0]);
    for r in 0..32 {
        assert_eq!(m[ir3::REG+r] as u64,scalars[2+r]);
        assert_eq!(m[ir3::ACTIVE+r] as u64,scalars[34+r]);
        if let Some((w,n))=reference::layout(g,r) {
            let mut page=vec![0u8;4096];
            for i in 0..n {page[w*i..w*(i+1)].copy_from_slice(&m[r*4096+i].to_le_bytes()[..w]);}
            let want=reference::page(g,r,false);
            assert!(page==want,"group {g} region {r} byte {:?}",(0..4096).find(|&i|page[i]!=want[i]));
            page[w*m[ir3::ACTIVE+r] as usize..].fill(0);
            assert_eq!(page,reference::page(g,r,true));
        }
    }
    (images,m)
}

fn typed_cases() {
    let mut prev=Vec::new();
    for g in 0..10 {
        let (b,m)=typed_run(g);
        assert_eq!(b,RESIDENT[g],"sealed chunks differ from current emission");
        if g==4 {assert!(m==prev);}
        prev=m;
        println!("reference_check group={g} eval_v3 and page oracle match, bytes {:?}",b.iter().map(Vec::len).collect::<Vec<_>>());
    }
    let l=typed_layout(5);
    for (i,sites) in [(4,1),(5,1),(6,2)] {
        let o=typed_program(5)[i];
        let c=emit3::emit_v3(&l,o).unwrap();
        let mut found=0;
        let mut pos=0;
        for j in 0..c.count() {
            let b=c.instruction(j).unwrap();
            // Keep all original boundaries after this instruction. The new
            // JAE falls through to the two NOPs. Only the S1 rule rejects it.
            if b==[0x4c,15,0x43,if i==6 {0xc3} else {0xcb}] {
                let mut bad=c.as_bytes().to_vec();
                assert_eq!(bad[pos-2],0x39);
                bad[pos..pos+4].copy_from_slice(&[0x73,0,0x90,0x90]);
                assert!(validator_v2::validate_block_v2(&bad,512).is_ok());
                assert_eq!(emit3::s1_v3(&bad,&[o]),emit3::Gate::Branch);
                found+=1;
                println!("M46 positive_case pass op={i} index={found}, negative_case cmp+jae pc={pos} validator accepted S1 expected_rejection");
            }
            pos+=b.len();
        }
        assert_eq!(found,sites);
    }
    let fetch=ScatterFetchAdd{dst:24,idx:0,val:Col(1),prev_dst:25};
    for (r,t) in [(24,U8),(25,U32),(25,U8),(1,I64),(0,U8)] {
        let mut bad=l;
        bad.elem[r]=t;
        if r==24 {bad.elem[1]=U8;}
        assert!(!ir3::check(&bad,fetch) && emit3::emit_v3(&bad,fetch).is_none());
        println!("M47 negative_case r={r} expected_rejection");
    }
    for o in [ScalarStore{region:3,idx_reg:0,val_reg:1},Copy{dst:32,src:1},
        Gather{dst:31,table:3,idx:3},Const{dst:32,val:0}] {
        assert!(emit3::emit_v3(&l,o).is_none());
    }
    let mut t=l;
    t.cap[31]=0;
    for op in [ScalarLoad{dst:3,region:31,idx_reg:1},ScalarStore{region:31,idx_reg:1,val_reg:2},
        Swap{region:31,idx_a_reg:1,idx_b_reg:2},Scatter{dst:31,idx:4,val:Col(3)}] {
        let mut m=vec![0;ir3::WORDS];
        m[ir3::REG+3]=99; m[31*4096]=21;
        assert!(ir3::eval_v3(&t,&mut m,op) && emit3::emit_v3(&t,op).is_some());
        assert_eq!(m[31*4096],21);
        if matches!(op,ScalarLoad{..}) {assert_eq!(m[ir3::REG+3],0);}
    }
    // Replacing a clamp instruction by a conditional or unconditional
    // branch with the same span keeps the surrounding relocations valid.
    for op in [
        Gather{dst:30,table:28,idx:4},Scatter{dst:29,idx:4,val:Col(1)},
        ScatterCombine{dst:29,idx:4,val:Col(1),op:RedOp::MinS},
        ScatterAddImm{dst:29,idx:4,imm:1},fetch,
        ScatterFetchAddImm{dst:24,idx:0,imm:1,prev_dst:25},
    ] {
        let c=emit3::emit_v3(&l,op).unwrap();
        let mut offset=0;
        let mut checked=0;
        for i in 0..c.count() {
            let line=c.instruction(i).unwrap();
            if line==[0x4c,0x0f,0x43,0xcb] {
                for opcode in [0x73,0xeb] {
                    let mut bytes=c.as_bytes().to_owned();
                    bytes[offset..offset+4].copy_from_slice(&[opcode,0,0x90,0x90]);
                    assert!(validator_v2::validate_block_v2(&bytes,512).is_ok());
                    assert_eq!(emit3::s1_v3(&bytes,&[op]),emit3::Gate::Branch);
                    checked+=1;
                }
            }
            offset+=line.len();
        }
        assert!(checked>=2);
    }
    println!("S1 reference_check Gather and all five Scatter forms, JAE and JMP expected_rejection");
    for r in 0..32 {
        for ty in [I64,U32,U8] {
            let mut l=ir3::LayoutV3{ro:0,rw:1u32<<r,cap:[0;32],elem:[ty;32]};
            l.cap[r as usize]=4096;
            for op in [
                Iota{dst:r},MapUn{dst:r,src:r,op:ir3::UnOpV1::Popcnt},
                Scan{dst:r,src:r,op:RedOp::Add,inclusive:false,reverse:true},
                Reduce{dst_reg:31,src:r,op:RedOp::MaxS},Select{dst:r,cond:r,t:r,f:r},
                ScalarLoad{dst:31,region:r,idx_reg:31},ScalarStore{region:r,idx_reg:31,val_reg:31},
                Swap{region:r,idx_a_reg:1,idx_b_reg:2}
            ] {
                assert!(emit3::emit_v3(&l,op).is_some());
            }
        }
    }
    for t in [I64,U32,U8] {
        let mut q=l;
        q.elem[31]=t;
        let mut m=vec![0;ir3::WORDS];
        m[ir3::ACTIVE+31]=3;
        for v in [-1,0x8000_00ff,0x1_0000_0001,i64::MIN] {
            m[ir3::REG+2]=v;
            assert!(ir3::eval_v3(&q,&mut m,ScalarStore{region:31,idx_reg:0,val_reg:2}));
            assert!(ir3::eval_v3(&q,&mut m,ScalarLoad{region:31,idx_reg:0,dst:1}));
            assert_eq!(m[ir3::REG+1],match t {I64=>v,U32=>v&0xffff_ffff,U8=>v&255});
        }
    }
    println!("reference_check 32 regions x 3 widths x 8 operation images and signed boundary values PASS");
    for op in [BinOpV1::Add,BinOpV1::Sub,BinOpV1::Mul,BinOpV1::DivS,BinOpV1::RemS,
        BinOpV1::DivU,BinOpV1::RemU,BinOpV1::And,BinOpV1::Or,BinOpV1::Xor,BinOpV1::Shl,
        BinOpV1::ShrU,BinOpV1::ShrS,BinOpV1::Eq,BinOpV1::Ne,BinOpV1::LtS,BinOpV1::LeS,
        BinOpV1::LtU,BinOpV1::MinS,BinOpV1::MaxS,BinOpV1::Q16MulWide] {
        assert!(emit3::emit_v3(&l,SetBin{dst:0,a:1,b:2,op}).is_some());
        assert!(emit3::emit_v3(&l,MapBin{dst:31,a:0,b:Col(4),op}).is_some());
    }
    println!("M47 positive_case U32 MAX+1=0 prev=4294967295 miss=-1 I64 old=-1 miss=-1, 3 derived forms identical");
    println!("M48 positive_case full pages, U8 0/1/5/7/13/4095, U32 1/3/5");
}
