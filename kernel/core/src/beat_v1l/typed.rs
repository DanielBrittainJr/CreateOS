//! Mixed-oracle input only. No compiler or interpreter is linked here.
use super::*;
use super::typed_bytes::GROUPS;
use ElemType::{I64,U32,U8};

const SHORT: [[usize;3];3]=[[0,1,5],[7,13,4095],[1,3,5]];

#[inline(never)]
fn install(rt:&mut KernelRuntime, chunks:&[&[u8]]) -> ProgramKey {
    rt.v1l_uninstall_program();
    let mut hashes=[[0u32;8];8];
    let mut input=[0u8;256];
    for (i,c) in chunks.iter().enumerate() {
        hashes[i]=sha256::sha256_bytes(c).words;
        for j in 0..32 {input[i*32+j]=hashes[i][j/4].to_be_bytes()[j%4];}
    }
    let hash=sha256::sha256_bytes(input.get(..chunks.len()*32).unwrap()).words;
    let digest=core::array::from_fn(|i| hash[i/4].to_be_bytes()[i%4]);
    require(rt.v1l_install_program(6,digest,chunks,hashes.get(..chunks.len()).unwrap()).is_ok(),
        "FATAL: V1L typed code\n");
    (6,digest)
}

#[inline(never)]
fn dirty(rt:&mut KernelRuntime,p:&mut PublisherV2) {
    let mut d=ingress(rt.v1l_pool_geometry(),0,0,3,|_|4096);
    for a in &mut d.grant.rw_out[..3] {a.elem=U8; a.page_count=1;}
    rt.v1l_install_inputs(p,d,|_,_|0xaa);
}

#[inline(never)]
fn release(rt:&mut KernelRuntime,p:&mut PublisherV2) {
    let d=ingress(rt.v1l_pool_geometry(),p.version(),47,1,|_|0);
    let cap=p.begin_ingress_v2(d).ok().unwrap();
    rt.v1l_commit_ingress(p,cap,|_,_|0);
}

fn sample(g:usize,r:usize,i:usize) -> i64 {
    if g<3 {
        if r==3 {1} else if g==2 {0x8000_0000+i as i64} else {i as i64}
    } else {
        match r {
            0=>[0,-1,2,1,0][i],
            1|2=>1,
            3=>250+i as i64,
            _=>[0,0xffff_ffff,2,1,0][i],
        }
    }
}

#[inline(never)]
fn seed(rt:&mut KernelRuntime,p:&mut PublisherV2,g:usize) {
    let count=if g<3 {4} else {5};
    let mut d=ingress(rt.v1l_pool_geometry(),p.version(),0,count,|r| {
        if g<3 {if r==3 {4096} else {SHORT[g][r]}}
        else if r==3 {257} else {5}
    });
    for r in 0..count {
        let a=&mut d.grant.rw_out[r];
        a.elem=if g<3 {if g==2 && r<3 {U32} else {U8}}
            else {[I64,U32,I64,U8,U32][r]};
        a.page_count=1;
    }
    if g<3 {
        let cap=p.begin_ingress_v2(d).ok().unwrap();
        rt.v1l_commit_ingress(p,cap,|r,i|sample(g,r,i));
    } else {
        rt.v1l_install_inputs(p,d,|r,i|sample(g,r,i));
    }
}

fn destination(g:usize,i:usize) -> (ElemType,usize) {
    if g<3 {if g==2 {(U32,1024)} else {(U8,4096)}}
    else {[(U32,2),(I64,5),(I64,2),(I64,5),(U8,257),(U32,2),(U8,5),(U8,3)][i]}
}

#[inline(never)]
fn wrong_type(p:&mut PublisherV2,d:&AttemptDescriptorV2,i:usize,t:ElemType) {
    let mut other=*d;
    other.grant.ro_in[i].elem=t;
    require(matches!(p.begin_attempt_v2(other),Err(PubErrV2::BlockBusy)),
        "FATAL: M38 expected_rejection\n");
}

#[inline(never)]
fn prepare(rt:&KernelRuntime,p:&mut PublisherV2,slot:&mut Option<AttemptCapV2>,g:usize,key:ProgramKey) {
    let h=rt.v1l_pool_geometry();
    let v=p.read_active();
    let count=if g<3 {3} else if g<10 {8} else if g<13 {1} else {3};
    let first=if (3..10).contains(&g) {24} else {16};
    let mut d=ingress(h,v.version,first,count,|_|0);
    d.beat_id=v.cursor+1;
    d.program_ver=key.0;
    d.program_digest=key.1;
    d.ro_mask=(1u32<<v.nblocks)-1;
    d.rw_mask=((1u32<<count)-1)<<first;
    d.grant.ro_in=v.out;
    d.grant.ro_in_count=v.nblocks as usize;
    for i in 0..v.nblocks as usize {d.grant.region_lens[i]=v.lens[i] as u16;}
    for i in 0..count {
        let (t,n)=if g<10 {destination(g,i)} else {(cols(g)[i],if g>=18 {5} else {rows(g)})};
        d.grant.rw_out[i].elem=t;
        d.grant.rw_out[i].page_count=(n*t.bytes()).div_ceil(4096).max(1) as u16;
        d.grant.region_lens[first+i]=n as u16;
    }
    if g==3 {
        wrong_type(p,&d,3,I64);
        wrong_type(p,&d,1,I64);
        wrong_type(p,&d,0,U32);
    }
    *slot=p.begin_attempt_v2(d).ok();
    require(slot.is_some(),"FATAL: M38 positive_case\n");
}

#[inline(never)]
fn retire(rt:&mut KernelRuntime,p:&mut PublisherV2,slot:&mut Option<AttemptCapV2>,g:usize) {
    let receipt=rt.v1l_finish(slot.take().unwrap(),true);
    require(p.commit_attempt_v2(receipt)==Ok(PublishOutcomeV2::Published),"FATAL: typed publish\n");
    let v=p.read_active();
    for i in 0..v.nblocks as usize {
        let (t,n)=destination(g,i);
        require(v.out[i].elem==t && v.lens[i] as usize==if g<3 {SHORT[g][i]} else {n},
            "FATAL: typed lengths\n");
    }
}

#[inline(never)]
pub(super) fn exercise(rt:&mut KernelRuntime,owner:&mut Option<PublisherV2>,
    slot:&mut Option<AttemptCapV2>,budget:u64) {
    for (g,&chunks) in GROUPS.iter().enumerate() {
        let phase=if g<3 {5+4*g as u8} else if g<18 {14+g as u8} else {32+2*(g-18) as u8};
        new_empty(owner,rt.v1l_pool_geometry());
        let p=owner.as_mut().unwrap();
        if g<3 {
            dirty(rt,p);
            rt.v1l_checkpoint(phase);
            release(rt,p);
        }
        if g<10 {seed(rt,p,g);} else {seed_control(rt,p,g);}
        let version=p.version();
        let free=p.free_blocks();
        if g<3 {rt.v1l_checkpoint(phase+1);}
        let key=install(rt,chunks);
        prepare(rt,p,slot,g,key);
        rt.v1l_map_attempt(p,slot.as_mut().unwrap());
        for (i,bytes) in chunks.iter().enumerate() {
            run_probe(rt,slot.as_ref().unwrap(),i,bytes,budget);
        }
        rt.v1l_checkpoint(if g<3 {phase+2} else {phase});
        if g<10 {retire(rt,p,slot,g);} else {retire_control(rt,p,slot,g,version,free);}
        if g>=18 {rt.v1l_checkpoint(phase+1);}
        if g<3 {rt.v1l_checkpoint(phase+3);}
        rt.v1l_uninstall_program();
    }
    let depth=kstack_high_water();
    log_str("V1L_KSTACK_HWM: ");
    log_dec(depth);
    log_str("\n");
    require(depth<=8600,"FATAL: typed stack threshold\n");
    log_str("V1L M38 typed grants U8 U32 I64 positive_case 3 expected_rejection 3 PASS\n");
    log_str("V1L M46 M47 M48 typed exits and publication PASS\n");
}

// The mixed boot alone binds these columns. No host compiler code is linked.
fn rows(g:usize)->usize {
    match g {10..=12=>3,13|14=>5,15..=17=>4096,_=>g-18}
}
fn cols(g:usize)->[ElemType;3] {
    match g {
        10..=12|14=>[I64,I64,I64],15=>[U32,I64,U32],16=>[I64,U32,U32],
        17=>[U32,U32,I64],_=>[U32,U32,U8],
    }
}
fn input(g:usize,c:usize,i:usize)->i64 {
    if g<13 {return [g as i64-8,11,22][i];}
    if c==2 {return 1;}
    if c==1 {
        return match g {
            15|16=>0xff00_0000+i as i64,14|17=>i64::MIN+(i*97) as i64,_=>211-(23*i) as i64,
        };
    }
    match g {
        13=>[u32::MAX as i64,1,1<<31,0,i32::MAX as i64][i],
        14=>[i64::MAX,0,i64::MIN,1,-1][i],
        15=>1<<31,16=>(4095-i) as i64,17=>(i%37) as i64,_=>[9,2][i],
    }
}
#[inline(never)]
fn seed_control(rt:&mut KernelRuntime,p:&mut PublisherV2,g:usize) {
    let count=if g<13 {1} else if g<18 {2} else {3};
    let n=rows(g);
    let mut d=ingress(rt.v1l_pool_geometry(),0,0,count,|_|n);
    let t=cols(g);
    for i in 0..count {
        let a=&mut d.grant.rw_out[i];
        a.elem=[t[0],t[2],U8][i];
        a.page_count=(a.elem.bytes()*n).div_ceil(4096).max(1) as u16;
    }
    rt.v1l_install_inputs(p,d,|c,i|input(g,c,i));
}

#[inline(never)]
fn retire_control(rt:&mut KernelRuntime,p:&mut PublisherV2,slot:&mut Option<AttemptCapV2>,
    g:usize,version:u64,free:usize) {
    let post=rt.v1l_scalar(slot.as_ref().unwrap());
    require(post==if g==12 {101} else if g<12 {100} else {0},"FATAL: control scalar\n");
    let receipt=rt.v1l_finish(slot.take().unwrap(),true);
    require(receipt.fuel_exhausted()==(g==12),"FATAL: R2 fuel receipt\n");
    let outcome=p.commit_attempt_v2(receipt);
    if g==12 {
        require(outcome==Ok(PublishOutcomeV2::Withheld(WithholdReasonV2::FuelExhausted))
            && p.version()==version && p.free_blocks()==free && p.nblocks()==1,
            "FATAL: R2 rollback\n");
        log_str("R2 passes=4 fuel=3 post="); log_dec(post as u64);
        log_str(" Withheld(FuelExhausted) version=");
        log_dec(version); log_str("->"); log_dec(p.version());
        log_str(" free="); log_dec(free as u64); log_str("->"); log_dec(p.free_blocks() as u64);
        log_str(" PASS\n");
    } else {
        let v=p.read_active();
        require(outcome==Ok(PublishOutcomeV2::Published) && v.version==version+1
            && v.nblocks==if g<13 {1} else {3}, "FATAL: control publish\n");
        for i in 0..v.nblocks as usize {
            require(v.out[i].elem==cols(g)[i] && v.lens[i] as usize==rows(g),"FATAL: control shape\n");
        }
        if g<13 {
            require(v.scalar==100,"FATAL: R2 scalar\n");
            log_str("R2 passes="); log_dec((g-8) as u64);
            log_str(" fuel=3 post="); log_dec(post as u64); log_str(" Published PASS\n");
        }
    }
}
