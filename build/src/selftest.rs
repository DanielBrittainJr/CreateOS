//! CreateOS v2 — Self-Test, N vs 10N Scaling Count Gate & Planted-Fault Controls.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Duration;

use cost_gate::{verdict, OVER, UNKNOWN, WITHIN};
use ecs_graph::{decide_one, should_propagate, EcsGraph, GraphErr, JobDecision};
use release_gate::{can_publish, Gate};

use crate::gates::{
    audit_efi_disasm, audit_efi_disasm_str, inspect_efi_stack, scan_gate8_totality_str,
    scan_trust_str,
};
use crate::json_lock::ToolLock;
use crate::runner::{
    commit_cache_atomic, compile_rustc_with_depfile, compute_recipe_key, prove_verus_crate,
    run_command_with_timeout, try_restore_cache,
};
use crate::sha256::{digest_to_key, sha256_bytes, to_hex};

fn make_temp_dir(prefix: &str) -> Result<PathBuf, String> {
    let base = std::env::temp_dir();
    let dir = base.join(format!("{prefix}-{}", std::process::id()));
    if dir.exists() {
        let _ = fs::remove_dir_all(&dir);
    }
    fs::create_dir_all(&dir).map_err(|e| format!("failed to create temp dir: {e}"))?;
    Ok(dir)
}

pub fn run_self_test(lock: &ToolLock, root: &Path) -> Result<(), String> {
    println!("=== CREATEOS v2 BUILD ENGINE SELF-TEST & SCALING SUITE ===");

    // -----------------------------------------------------------------------
    // 1. NIST SHA-256 vectors + Gate 1 Tool Lock
    // -----------------------------------------------------------------------
    let h_empty = to_hex(&sha256_bytes(b""));
    if h_empty != "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" {
        return Err(format!("FAIL [SHA-256 empty vector]: got {h_empty}"));
    }
    let h_abc = to_hex(&sha256_bytes(b"abc"));
    if h_abc != "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" {
        return Err(format!("FAIL [SHA-256 abc vector]: got {h_abc}"));
    }
    let lock_errs = lock.check_all();
    if !lock_errs.is_empty() {
        return Err(format!("FAIL [Gate 1 tools.lock.json]: {:?}", lock_errs));
    }
    if lock.qemu_dll_files.is_empty() {
        return Err("FAIL [Gate 1 qemu.lock.json]: empty QEMU DLL closure!".into());
    }
    println!(
        "PASS [1/8 Gate 1 & SHA-256] NIST vectors ok; all locked tool + {} sysroot + {} QEMU DLL SHA-256 hashes match.",
        lock.sysroot_files.len(),
        lock.qemu_dll_files.len()
    );

    // -----------------------------------------------------------------------
    // 2. Verus-Proved Flat ECS N vs 10N Scaling Count Gate + Planted Faults
    // -----------------------------------------------------------------------
    let mut scaling_report = Vec::new();
    for &extra_jobs in &[10usize, 100, 1000] {
        // Files: 0 (edited input), 1 (job0 output), 2 (shared unrelated input), 3..3+extra_jobs (unrelated outputs)
        let mut g = EcsGraph::new(3 + extra_jobs);
        let j0 = g
            .register_job(vec![0], 1, vec![])
            .map_err(|e| format!("register j0 failed: {e:?}"))?;
        if j0 != 0 {
            return Err("expected j0 == 0".into());
        }
        for k in 0..extra_jobs {
            g.register_job(vec![2], 3 + k, vec![])
                .map_err(|e| format!("register extra job {k} failed: {e:?}"))?;
        }
        let mut reader = g.open_reader();
        let affected = g.collect_affected(&mut reader, 0);
        let visits = reader.observed_count();
        if affected != vec![0] || visits != 1 || reader.observed_at(0) != Some(0) {
            return Err(format!(
                "FAIL [N vs 10N count gate N={extra_jobs}]: affected={affected:?} visits={visits}"
            ));
        }
        scaling_report.push(format!("N={extra_jobs}->visits={visits}"));
    }

    // Early cutoff & decision checks
    if decide_one(true, true, true) != JobDecision::Reuse
        || decide_one(false, true, true) != JobDecision::Run
        || should_propagate(true)
        || !should_propagate(false)
    {
        return Err("FAIL [ECS decide_one / early_cutoff]".into());
    }

    // Planted Faults on ECS Graph: missing_link (cycle / dup producer / bad file id) & extra_scan
    {
        let mut g = EcsGraph::new(4);
        let j0 = g.register_job(vec![0], 1, vec![]).map_err(|e| format!("{e:?}"))?;
        // Duplicate producer on file 1 MUST fail
        if g.register_job(vec![0], 1, vec![]) != Err(GraphErr::DuplicateOutput) {
            return Err("FAIL [plant duplicate_output]: was not rejected!".into());
        }
        // Self-cycle or forward dep (dep >= next job id 1) MUST fail
        if g.register_job(vec![1], 2, vec![1]) != Err(GraphErr::CycleOrInvalidDep) {
            return Err("FAIL [plant cycle_dep]: was not rejected!".into());
        }
        // Invalid FileId MUST fail
        if g.register_job(vec![99], 2, vec![j0]) != Err(GraphErr::InvalidFileId) {
            return Err("FAIL [plant invalid_file_id]: was not rejected!".into());
        }
        // Plant `extra_scan`: reading an unrelated job increases Reader::observed_count past affected.len()
        let _j1 = g.register_job(vec![2], 3, vec![]).map_err(|e| format!("{e:?}"))?;
        let mut reader = g.open_reader();
        let affected = g.collect_affected(&mut reader, 0);
        let _ = reader.read_output(1); // planted extra scan!
        if reader.observed_count() == affected.len() {
            return Err("FAIL [plant extra_scan]: extra read was not detected by Reader!".into());
        }
    }
    println!(
        "PASS [2/8 Proved Flat ECS N vs 10N] {} (O(1) visits); rejected dup-producer, cycle, bad-id, extra_scan.",
        scaling_report.join(", ")
    );

    // -----------------------------------------------------------------------
    // 3. Verus-Proved O(1) Release Gate + Planted Faults
    // -----------------------------------------------------------------------
    {
        let src_key = digest_to_key(&sha256_bytes(b"source-tree-v1"));
        let img_key = digest_to_key(&sha256_bytes(b"bootx64-efi-v1"));
        let wrong_img_key = digest_to_key(&sha256_bytes(b"bootx64-efi-TAMPERED"));

        let mut sg = Gate::new(src_key, 1);
        let mut ig = Gate::new(img_key, 1);
        sg.add_required();
        ig.add_required();

        // Dispatch slot 0, then re-dispatch slot 0 -> first ticket is STALE!
        let stale_t = sg.dispatch(0).ok_or("dispatch failed")?;
        let fresh_t = sg.dispatch(0).ok_or("re-dispatch failed")?;
        if sg.report(stale_t, true) {
            return Err("FAIL [plant stale_ticket]: stale ticket was accepted!".into());
        }
        if !sg.report(fresh_t, true) {
            return Err("FAIL [fresh source ticket rejected]".into());
        }

        // Plant `failed_wins`: fail then try to pass on same ticket -> must remain blocked!
        let it1 = ig.dispatch(0).ok_or("image dispatch failed")?;
        if !ig.report(it1, false) {
            return Err("FAIL [image fail report rejected]".into());
        }
        let _ = ig.report(it1, true);
        if can_publish(&sg, src_key, 1, &ig, img_key, 1) {
            return Err("FAIL [plant failed_wins]: failed image was permitted!".into());
        }

        // Clean re-dispatch -> pass
        let it2 = ig.dispatch(0).ok_or("image re-dispatch failed")?;
        if !ig.report(it2, true) {
            return Err("FAIL [image retry pass rejected]".into());
        }
        if !can_publish(&sg, src_key, 1, &ig, img_key, 1) {
            return Err("FAIL [Gate can_publish]: clean passed gates were rejected!".into());
        }
        if sg.blocking_count() != sg.full_recount() || ig.blocking_count() != ig.full_recount() {
            return Err("FAIL [Gate O(1) blocking != full_recount]".into());
        }
        // Plant `wrong_image`: 1-bit different BOOTX64.EFI key MUST be refused!
        if can_publish(&sg, src_key, 1, &ig, wrong_img_key, 1) {
            return Err("FAIL [plant wrong_image]: tampered BOOTX64.EFI key was permitted!".into());
        }
    }
    println!("PASS [3/8 Proved O(1) Release Gate] Clean publish ok; rejected stale_ticket, failed_wins, wrong_image.");

    // -----------------------------------------------------------------------
    // 4. Verus-Proved Cost Gate (R11) + Planted Faults
    // -----------------------------------------------------------------------
    {
        let card = vec![10u32, 5];
        let costs = vec![100u32, 200]; // floor = 2000 hundredths = 20.00 units; margin 150 -> 30.00 units
        if verdict(&card, &costs, 150, 29) != WITHIN {
            return Err("FAIL [cost_gate]: expected WITHIN".into());
        }
        if verdict(&card, &costs, 150, 31) != OVER {
            return Err("FAIL [plant cost_over_limit]: expected OVER".into());
        }
        if verdict(&card, &costs, 0, 1) != UNKNOWN {
            return Err("FAIL [plant cost_zero_margin]: expected UNKNOWN".into());
        }
        if verdict(&vec![u32::MAX, u32::MAX], &vec![u32::MAX, u32::MAX], 150, 1) != UNKNOWN {
            return Err("FAIL [plant cost_overflow]: expected UNKNOWN".into());
        }
    }
    println!("PASS [4/8 Proved Cost Gate] WITHIN / OVER / UNKNOWN (zero-margin, overflow) verified.");

    // -----------------------------------------------------------------------
    // 5. Runner Trust Plants (R3 .d undeclared_read, cache tamper/swap, timeout)
    // -----------------------------------------------------------------------
    let tdir = make_temp_dir("createos-v2-selftest")?;
    let res = run_temp_tests(lock, root, &tdir);
    let _ = fs::remove_dir_all(&tdir);
    res?;

    println!("=== ALL 9 BUILD ENGINE & M0/GATE-2B SUITES PASSED ===");
    Ok(())
}

fn run_temp_tests(lock: &ToolLock, root: &Path, tdir: &Path) -> Result<(), String> {
    // 5a. Runner cache tamper / foreign key / swapped output / job rename
    {
        let cdir = tdir.join("cache-trust");
        let work = tdir.join("work-trust");
        fs::create_dir_all(&work).map_err(|e| e.to_string())?;
        let fa = work.join("a.bin");
        let fb = work.join("b.bin");
        fs::write(&fa, b"AAA-FIRST-OUTPUT").map_err(|e| e.to_string())?;
        fs::write(&fb, b"BBB-SECOND-OUTPUT").map_err(|e| e.to_string())?;

        let mut tools = BTreeMap::new();
        tools.insert("tool".into(), "deadbeef".into());
        let k1 = compute_recipe_key("test", "job_alpha", &tools, &[], &[("in".into(), fa.clone())])?;
        let k2 = compute_recipe_key("test", "job_beta", &tools, &[], &[("in".into(), fa.clone())])?;
        if k1 == k2 {
            return Err("FAIL [plant job_rename]: renaming job produced identical recipe key!".into());
        }

        let outs = vec![("a.bin".into(), fa.clone()), ("b.bin".into(), fb.clone())];
        let _ = commit_cache_atomic(&cdir, &k1, &outs, "ok log")?;

        // Clean hit
        let dst_a = work.join("out_a.bin");
        let dst_b = work.join("out_b.bin");
        let dst_outs = vec![("a.bin".into(), dst_a.clone()), ("b.bin".into(), dst_b.clone())];
        if try_restore_cache(&cdir, &k1, &dst_outs).is_none() {
            return Err("FAIL [cache restore]: clean multi-output cache missed!".into());
        }

        // Plant `foreign_cache`: copy entry under foreign key k2 -> MUST be rejected!
        let foreign_dir = cdir.join(&k2);
        fs::create_dir_all(&foreign_dir).map_err(|e| e.to_string())?;
        for f in ["manifest.txt", "log.txt", "a.bin", "b.bin"] {
            fs::copy(cdir.join(&k1).join(f), foreign_dir.join(f)).map_err(|e| e.to_string())?;
        }
        if try_restore_cache(&cdir, &k2, &dst_outs).is_some() {
            return Err("FAIL [plant foreign_cache]: copied foreign cache entry was accepted!".into());
        }

        // Plant `swapped_outputs`: swap a.bin and b.bin inside k1 cache -> MUST be rejected!
        let tmp_swap = cdir.join(&k1).join("swap.tmp");
        fs::rename(cdir.join(&k1).join("a.bin"), &tmp_swap).map_err(|e| e.to_string())?;
        fs::rename(cdir.join(&k1).join("b.bin"), cdir.join(&k1).join("a.bin"))
            .map_err(|e| e.to_string())?;
        fs::rename(&tmp_swap, cdir.join(&k1).join("b.bin")).map_err(|e| e.to_string())?;
        if try_restore_cache(&cdir, &k1, &dst_outs).is_some() {
            return Err("FAIL [plant swapped_outputs]: swapped cache artifacts were accepted!".into());
        }
    }

    // 5b. Plant `undeclared_read` via real rustc `.d` depfile enforcement (R3)
    {
        let repo = tdir.join("fake-repo");
        fs::create_dir_all(&repo).map_err(|e| e.to_string())?;
        let main_rs = repo.join("main.rs");
        let secret_rs = repo.join("secret.rs");
        fs::write(&secret_rs, "pub fn x() -> u32 { 42 }\n").map_err(|e| e.to_string())?;
        fs::write(&main_rs, "mod secret;\nfn main() { let _ = secret::x(); }\n")
            .map_err(|e| e.to_string())?;

        let cache = tdir.join("r3-cache");
        let exe_out = tdir.join("r3-out").join("test.exe");
        let dep_out = tdir.join("r3-out").join("test.d");
        let r_bad = compile_rustc_with_depfile(
            lock,
            &repo,
            "r3_undeclared_plant",
            &main_rs,
            &[], // Intentionally omit secret.rs!
            &["--edition".into(), "2021".into()],
            &[("test.exe".into(), exe_out.clone())],
            &dep_out,
            &cache,
            Duration::from_secs(30),
        )?;
        if r_bad.ok || r_bad.undeclared_reads.is_empty() {
            return Err("FAIL [plant undeclared_read]: rustc .d depfile did NOT catch undeclared secret.rs!".into());
        }
        // Cache MUST stay empty after R3 violation!
        if cache.exists() && fs::read_dir(&cache).map(|mut d| d.next().is_some()).unwrap_or(false) {
            return Err("FAIL [plant undeclared_read]: failed R3 job polluted cache!".into());
        }

        // Now declare secret.rs -> MUST succeed and hit cache on 2nd run!
        let r_good1 = compile_rustc_with_depfile(
            lock,
            &repo,
            "r3_declared_ok",
            &main_rs,
            &[secret_rs.clone()],
            &["--edition".into(), "2021".into()],
            &[("test.exe".into(), exe_out.clone())],
            &dep_out,
            &cache,
            Duration::from_secs(30),
        )?;
        let r_good2 = compile_rustc_with_depfile(
            lock,
            &repo,
            "r3_declared_ok",
            &main_rs,
            &[secret_rs],
            &["--edition".into(), "2021".into()],
            &[("test.exe".into(), exe_out)],
            &dep_out,
            &cache,
            Duration::from_secs(30),
        )?;
        if !r_good1.ok || r_good1.cache_hit || !r_good2.ok || !r_good2.cache_hit {
            return Err("FAIL [R3 declared compile]: expected Miss -> Hit".into());
        }
    }

    // 5c. Plant `job_timeout`: runaway child MUST be cleanly killed past hard timeout
    {
        let self_exe = std::env::current_exe().map_err(|e| format!("current_exe failed: {e}"))?;
        let res = run_command_with_timeout(
            &self_exe,
            &["--internal-sleep-10s".into()],
            None,
            &[],
            Duration::from_millis(200),
        )?;
        if !res.timed_out || res.elapsed_ms > 5000 {
            return Err(format!(
                "FAIL [plant job_timeout]: timed_out={} elapsed={}ms",
                res.timed_out, res.elapsed_ms
            ));
        }
    }
    println!("PASS [5/8 Runner Trust & R3] Caught undeclared_read (cache blocked), foreign_cache, swapped_outputs, job_rename, job_timeout.");

    // -----------------------------------------------------------------------
    // 6. Gate 2 (Trust), Gate 8 (Totality), Gate 3 & 4 (Verus Cache + Anti-Vacuity)
    // -----------------------------------------------------------------------
    {
        let empty_allow: BTreeSet<&str> = BTreeSet::new();
        let plants = [
            ("assume", "fn f() { assume(false); }\n", true),
            ("ext_body", "#[verifier::external_body]\nfn f() {}\n", true),
            ("ghost_split", "#[cfg(verus_keep_ghost)]\nfn f() {}\n", true),
            ("ghost_body_split", "#[cfg(verus_keep_ghost_body)]\nfn f() {}\n", true),
            ("in_verif_split", "#[cfg(verus_in_verification)]\nfn f() {}\n", true),
            ("verify_core_split", "#[cfg(verus_verify_core)]\nfn f() {}\n", true),
            ("kernel_float", "fn f(x: f32) -> f32 { x }\n", true),
            ("no_dec", "#[verifier::exec_allows_no_decreases_clause]\nfn f() {}\n", true),
            ("macro_rules", "macro_rules! m { () => {}; }\n", true),
            ("include_str", "const S: &str = include_str!(\"x\");\n", true),
            ("std_leak", "fn f() { let _ = std::vec::Vec::<u8>::new(); }\n", true),
            // Adversarial lexer & token-stream stress-test plants (Sonnet 5.5 red-team):
            ("br_raw_backslash", "fn f() { let _a = br\"\\\"; assume(false); let _b = \"\"; }\n", true),
            ("cr_raw_backslash", "fn f() { let _a = cr\"\\\"; assume(false); let _b = \"\"; }\n", true),
            ("split_line_assume", "fn f() { assume\n(false); }\n", true),
            ("raw_ident_assume", "fn f() { r#assume(false); }\n", true),
            // Neon XHigh adversarial Gate 2 negative controls:
            ("verifier_paren_external", "#[verifier(external)]\nfn f() {}\n", true),
            ("paren_assume", "fn f() { (assume)(false); }\n", true),
            ("aliased_assume", "fn f() { let g = assume; g(false); }\n", true),
            ("naked_asm", "fn f() { core::arch::naked_asm!(\"ret\"); }\n", true),
            ("core_no_mangle", "#[no_mangle]\npub fn spoof() {}\n", true),
            ("core_link_section", "#[link_section = \".kpti\"]\npub fn spoof() {}\n", true),
            ("external_path_attr", "#[path = \"C:/tmp/evil.rs\"]\nmod evil;\n", true),
            ("verus_broadcast", "broadcast proof fn ax() ensures true {}\n", true),
            ("verus_axiom_fn", "verus! { axiom fn ax() ensures false; }\n", true),
            ("verus_verify_external", "#[verus_verify(external)]\npub fn f() -> bool { false }\n", true),
            ("verus_spec_attr", "#[verus_spec]\npub fn f() -> bool { false }\n", true),
            ("attr_external_generic", "#[vstd::contrib::external]\npub fn f() -> bool { false }\n", true),
            ("verus_integer_ring", "proof fn r(x: int) { assert(x == x) by (integer_ring); }\n", true),
        ];
        for (name, code, ban_std) in plants {
            let (v, _) = scan_trust_str(name, code, true, ban_std, &empty_allow);
            if v.is_empty() {
                return Err(format!("FAIL [Gate 2 plant {name}]: NOT CAUGHT!"));
            }
        }
        let (v_clean, _) = scan_trust_str(
            "clean.rs",
            "// comment mentioning assume(false), f32, and std::vec\nfn ok(x: u64) -> u64 { x }\n",
            true,
            true,
            &empty_allow,
        );
        if !v_clean.is_empty() {
            return Err(format!("FAIL [Gate 2 clean false positive]: {v_clean:?}"));
        }
        // Split-line `asm\n!(...)` & brace-delimited `asm!{...}` honest asm counter checks
        let split_asm = "fn bad() { unsafe { core::arch::asm\n!(\n\"nop\"\n); } }\n";
        let (v_split, n_split) = scan_trust_str("split_asm.rs", split_asm, true, true, &empty_allow);
        if v_split.is_empty() || n_split != 1 {
            return Err(format!("FAIL [Gate 2 split-line asm bypass]: hits={} asm_lines={}", v_split.len(), n_split));
        }
        let brace_asm = "fn bad() { unsafe { asm!{\n\"nop\"\n\"nop\"\n}; } }\n";
        let (_, n_brace) = scan_trust_str("brace_asm.rs", brace_asm, true, true, &empty_allow);
        if n_brace != 2 {
            return Err(format!("FAIL [Gate 2 brace asm count]: expected 2, got {}", n_brace));
        }
        let semi_asm = "fn bad() { unsafe { asm!(\"nop; nop; nop\"); } }\n";
        let (_, n_semi) = scan_trust_str("semi_asm.rs", semi_asm, true, true, &empty_allow);
        if n_semi != 3 {
            return Err(format!("FAIL [Gate 2 semicolon-packed asm count]: expected 3, got {}", n_semi));
        }

        // Gate 8 totality plants
        let g8_bad_req = "pub fn bad(x: u32) -> u32 requires x < 10 { x }\n";
        if scan_gate8_totality_str("g8_req", g8_bad_req).is_empty() {
            return Err("FAIL [Gate 8 plant pub_requires]: NOT CAUGHT!".into());
        }
        let g8_bad_field = "pub struct S { pub x: u32 }\nimpl S { #[verifier::type_invariant] spec fn inv(self) -> bool { self.x < 5 } }\n";
        if scan_gate8_totality_str("g8_field", g8_bad_field).is_empty() {
            return Err("FAIL [Gate 8 plant pub_field]: NOT CAUGHT!".into());
        }
        let g8_bad_path_impl = "pub struct S { pub x: u32 }\nimpl crate::S { #[verifier::type_invariant] spec fn inv(self) -> bool { self.x < 5 } }\n";
        if scan_gate8_totality_str("g8_path_impl", g8_bad_path_impl).is_empty() {
            return Err("FAIL [Gate 8 plant impl crate::S]: NOT CAUGHT!".into());
        }
        let g8_bad_pub_exec = "pub exec fn bypass(x: u64) -> u64 requires x > 0 { x }\n";
        if scan_gate8_totality_str("g8_pub_exec", g8_bad_pub_exec).is_empty() {
            return Err("FAIL [Gate 8 plant pub exec fn]: NOT CAUGHT!".into());
        }
        let g8_bad_trait = "pub trait Bypass { fn bad(&self, x: u64) -> u64 requires x > 0 { x } }\n";
        if scan_gate8_totality_str("g8_pub_trait", g8_bad_trait).is_empty() {
            return Err("FAIL [Gate 8 plant pub trait fn]: NOT CAUGHT!".into());
        }
        let g8_good = "pub struct S { x: u32 }\nimpl S {\n  #[verifier::type_invariant]\n  spec fn inv(self) -> bool { self.x < 5 }\n  pub proof fn lemma(a: int) requires a > 0 {}\n  pub fn total(x: u32) -> u32 ensures true { x }\n}\n";
        let g8_ok = scan_gate8_totality_str("g8_good", g8_good);
        if !g8_ok.is_empty() {
            return Err(format!("FAIL [Gate 8 clean false positive]: {g8_ok:?}"));
        }

        // Gate 3 & 4: real verus-core Miss -> Hit + anti-vacuity assert(false)
        let good_rs = tdir.join("good_v.rs");
        fs::write(
            &good_rs,
            "use vstd::prelude::*;\nverus! {\npub fn add_one(x: u32) -> (r: u32) ensures x < 100 ==> r == x + 1 { if x < 100 { x + 1 } else { x } }\n}\n",
        )
        .map_err(|e| e.to_string())?;
        let v_cache = tdir.join("verus-cache");
        let r1 = prove_verus_crate(
            lock,
            "core",
            "good_v",
            &good_rs,
            &tdir.join("vout1"),
            &v_cache,
            &[],
            true,
            true,
            1,
            Duration::from_secs(60),
        )?;
        let r2 = prove_verus_crate(
            lock,
            "core",
            "good_v",
            &good_rs,
            &tdir.join("vout2"),
            &v_cache,
            &[],
            true,
            true,
            1,
            Duration::from_secs(60),
        )?;
        if !r1.ok || r1.cache_hit || !r2.ok || !r2.cache_hit {
            return Err(format!(
                "FAIL [Gate 3 verus cache]: r1=(ok={},hit={}) r2=(ok={},hit={})\n{}",
                r1.ok, r1.cache_hit, r2.ok, r2.cache_hit, r1.log
            ));
        }

        let bad_rs = tdir.join("vacuity_plant.rs");
        fs::write(
            &bad_rs,
            "use vstd::prelude::*;\nverus! {\npub proof fn must_fail() { assert(false); }\n}\n",
        )
        .map_err(|e| e.to_string())?;
        let rb = prove_verus_crate(
            lock,
            "core",
            "vacuity_plant",
            &bad_rs,
            &tdir.join("vout3"),
            &v_cache,
            &[],
            false,
            false,
            1,
            Duration::from_secs(60),
        )?;
        if rb.ok {
            return Err("FAIL [Gate 4 anti-vacuity]: assert(false) was NOT rejected!".into());
        }
    }
    println!("PASS [6/8 Gates 2, 3, 4 & 8] Caught 28 trust plants (incl. axiom/verus_verify(external)/verifier(external)/naked_asm/linker_attr/path), split+semi asm ratchet, 5 Gate 8 plants; Verus Miss->Hit & assert(false) verified.");

    // -----------------------------------------------------------------------
    // 7. Hardened Gate 5, Gate 5b (Privileged Census & .kpti), Gate 6 (.pdata)
    // -----------------------------------------------------------------------
    {
        // Synthetic disassembly checks for Hardened Gate 5 (*64, memory-only x87, regs) & Gate 5b
        let simd_samples = [
            "Disassembly of section .text:\n  1000: 66 48 0f 6e c0\tmovq\txmm0, rax\n",
            "Disassembly of section .text:\n  1005: c5 f5 ef c9\tvpxor\tymm1, ymm1, ymm1\n",
            "Disassembly of section .text:\n  1008: 62 f1 7d 48 ef ff\tvpxord\tzmm31, zmm31, zmm31\n",
            "Disassembly of section .text:\n  100a: d9 c0\tfld\tst(0)\n",
            "Disassembly of section .text:\n  100c: 48 0f ae 28\txrstor64\t[rax]\n",
            "Disassembly of section .text:\n  1010: d9 28\tfldcw\tword ptr [rax]\n",
            "Disassembly of section .text:\n  1012: df e0\tfnstsw\tax\n",
            "Disassembly of section .text:\n  1014: 0f 77\temms\n",
        ];
        for s in simd_samples {
            let a = audit_efi_disasm_str(s, 0, false, None);
            if a.simd_hits.is_empty() {
                return Err(format!("FAIL [Gate 5 hardened missed]: {}", s.trim()));
            }
        }
        // Verify `.kpti` xrstor64 + `.text` xsetbv allowlist & `verw` non-SIMD census
        let kpti_ok = "Disassembly of section .text:\n  1000: 0f 01 d1\txsetbv\nDisassembly of section .kpti:\n  2000: fc\tcld\n  2001: 0f 01 ca\tclac\n  2004: 48 0f ae 28\txrstor64\t[rax]\n  2008: 0f 00 28\tverw\tword ptr [rax]\n";
        let a_ok = audit_efi_disasm_str(kpti_ok, 0, true, Some(4096));
        if !a_ok.simd_hits.is_empty()
            || !a_ok.banned_priv_hits.is_empty()
            || a_ok.kpti_xrstor64_count != 1
            || a_ok.text_xsetbv_count != 1
        {
            return Err(format!("FAIL [Gate 5/5b clean .kpti/.text false positive]: {a_ok:?}"));
        }
        // Negative plants for M7: 2nd xrstor64, xrstor64 in .text, 32-bit xrstor in .kpti, 2nd xsetbv, xsetbv in .kpti
        let bad_xsave_samples = [
            "Disassembly of section .kpti:\n  2000: 48 0f ae 28\txrstor64\t[rax]\n  2004: 48 0f ae 28\txrstor64\t[rax]\n",
            "Disassembly of section .text:\n  1000: 48 0f ae 28\txrstor64\t[rax]\n",
            "Disassembly of section .kpti:\n  2000: 0f ae 28\txrstor\t[rax]\n",
            "Disassembly of section .text:\n  1000: 0f 01 d1\txsetbv\n  1003: 0f 01 d1\txsetbv\n",
            "Disassembly of section .kpti:\n  2000: 0f 01 d1\txsetbv\n",
        ];
        for s in bad_xsave_samples {
            let ab = audit_efi_disasm_str(s, 0, true, Some(4096));
            if ab.simd_hits.is_empty() {
                return Err(format!("FAIL [Gate 5 M7 xsave/xsetbv plant missed]: {}", s.trim()));
            }
        }
        // Negative plants for Neon M3: missing xrstor64/xsetbv, fxtract, addr32-prefixed syscall, (bad) in .kpti
        let a_missing = audit_efi_disasm_str("Disassembly of section .kpti:\n  2000: fc\tcld\n", 0, true, Some(4096));
        if a_missing.banned_priv_hits.len() < 2 {
            return Err(format!("FAIL [Gate 5b Neon M3 missing xrstor64/xsetbv not caught]: {a_missing:?}"));
        }
        let a_fxtract = audit_efi_disasm_str("Disassembly of section .text:\n  1000: d9 f4\tfxtract\n", 0, false, None);
        if a_fxtract.simd_hits.is_empty() {
            return Err("FAIL [Gate 5 Neon M3 fxtract missed]".into());
        }
        let a_prefixed = audit_efi_disasm_str("Disassembly of section .text:\n  1000: 67 0f 05\taddr32 syscall\n", 0, false, None);
        if a_prefixed.banned_priv_hits.is_empty() {
            return Err("FAIL [Gate 5b Neon M3 addr32 syscall missed]".into());
        }
        let a_bad_kpti = audit_efi_disasm_str("Disassembly of section .kpti:\n  2000: ff\t(bad)\n", 0, false, Some(4096));
        if a_bad_kpti.banned_priv_hits.is_empty() {
            return Err("FAIL [Gate 5b (bad) in .kpti missed]".into());
        }
        // llvm-objdump emits `<unknown>` for undecodable bytes in .kpti
        let a_unk_kpti = audit_efi_disasm_str("Disassembly of section .kpti:\n  2000: 06\t<unknown>\n", 0, false, Some(4096));
        if a_unk_kpti.banned_priv_hits.is_empty() {
            return Err("FAIL [Gate 5b M1 <unknown> in .kpti missed]".into());
        }
        let a_xaq = audit_efi_disasm_str("Disassembly of section .text:\n  1000: f2 0f 05\txacquire syscall\n", 0, false, None);
        if a_xaq.banned_priv_hits.is_empty() {
            return Err("FAIL [Gate 5b xacquire syscall missed]".into());
        }
        // Oversized .kpti > 4096 MUST fail Gate 5b!
        let a_big = audit_efi_disasm_str(kpti_ok, 0, true, Some(4097));
        if a_big.banned_priv_hits.is_empty() {
            return Err("FAIL [Gate 5b plant .kpti > 4096B]: NOT CAUGHT!".into());
        }
        // Banned privileged + VMX opcodes MUST fail Gate 5b! (H5)
        for op in ["syscall", "swapgs", "popfq", "std", "stac", "sysenter", "vmcall", "vmxon", "vmlaunch", "invept"] {
            let sample = format!("Disassembly of section .text:\n  1000: 0f 05\t{op}\n");
            let ab = audit_efi_disasm_str(&sample, 0, false, None);
            if ab.banned_priv_hits.is_empty() {
                return Err(format!("FAIL [Gate 5b plant {op}]: NOT CAUGHT!"));
            }
        }

        // Real .efi compilation for Gate 5 SSE plant & Gate 6 .pdata ceiling plant
        let efi_src = tdir.join("efi_test.rs");
        fs::write(
            &efi_src,
            concat!(
                "#![no_std]\n#![no_main]\n",
                "#[panic_handler]\nfn panic(_: &core::panic::PanicInfo) -> ! { loop {} }\n",
                "#[allow(suspicious_runtime_symbol_definitions)]\n#[no_mangle]\n",
                "pub unsafe extern \"C\" fn memset(dst: *mut u8, val: i32, n: usize) -> *mut u8 {\n",
                "    let mut i = 0; while i < n { *dst.add(i) = val as u8; i += 1; } dst\n}\n",
                "#[inline(never)]\nfn work(x: u64) -> u64 {\n",
                "    let mut buf = [0u64; 64];\n",
                "    buf[(x & 63) as usize] = x.wrapping_add(1);\n",
                "    core::hint::black_box(&buf);\n    buf[0]\n}\n",
                "#[no_mangle]\npub extern \"efiapi\" fn efi_main(_h: usize, _st: usize) -> usize { work(3) as usize }\n"
            ),
        )
        .map_err(|e| e.to_string())?;

        let sysroot_str = lock.sysroot_dir.to_string_lossy().into_owned();
        let base_args: Vec<String> = [
            "--sysroot", sysroot_str.as_str(),
            "--edition", "2021",
            "--target", "x86_64-pc-windows-msvc",
            "-C", "panic=abort",
            "-C", "overflow-checks=on",
            "-C", "opt-level=2",
            "-C", "linker=rust-lld",
            "-C", "linker-flavor=lld-link",
            "-C", "link-arg=/subsystem:efi_application",
            "-C", "link-arg=/entry:efi_main",
            "-C", "link-arg=/nodefaultlib",
            "-C", "link-arg=/Brepro",
            "-C", "link-arg=/DEBUG:NONE",
        ]
        .iter()
        .map(|s| (*s).to_string())
        .collect();

        // (a) SSE-leaking .efi MUST be caught by Gate 5
        let sse_efi = tdir.join("sse_plant.efi");
        let mut sse_args = base_args.clone();
        sse_args.push(efi_src.to_string_lossy().into_owned());
        sse_args.push("-o".into());
        sse_args.push(sse_efi.to_string_lossy().into_owned());
        let p_sse = run_command_with_timeout(
            &lock.rustc_exe()?.path,
            &sse_args,
            None,
            &[("RUSTUP_TOOLCHAIN", &lock.toolchain_name)],
            Duration::from_secs(30),
        )?;
        if p_sse.exit_code != Some(0) {
            return Err(format!("failed building sse_plant.efi: {}", p_sse.stderr));
        }
        let sse_audit = audit_efi_disasm(lock, &sse_efi, 0, false)?;
        if sse_audit.simd_hits.is_empty() {
            return Err("FAIL [Gate 5 SSE .efi plant]: got 0 hits!".into());
        }

        // (b) Clean -sse,-sse2 .efi MUST pass Gate 5, Gate 5b, and Gate 6 (and fail Gate 6 at 256B ceiling)
        let clean_efi = tdir.join("clean.efi");
        let mut clean_args = base_args;
        clean_args.extend(
            [
                "-C", "target-feature=-sse,-sse2",
                "-C", "no-vectorize-loops",
                "-C", "no-vectorize-slp",
            ]
            .iter()
            .map(|s| (*s).to_string()),
        );
        clean_args.push(efi_src.to_string_lossy().into_owned());
        clean_args.push("-o".into());
        clean_args.push(clean_efi.to_string_lossy().into_owned());
        let p_cln = run_command_with_timeout(
            &lock.rustc_exe()?.path,
            &clean_args,
            None,
            &[("RUSTUP_TOOLCHAIN", &lock.toolchain_name)],
            Duration::from_secs(30),
        )?;
        if p_cln.exit_code != Some(0) {
            return Err(format!("failed building clean.efi: {}", p_cln.stderr));
        }
        let clean_audit = audit_efi_disasm(lock, &clean_efi, 0, false)?;
        if !clean_audit.simd_hits.is_empty() || !clean_audit.banned_priv_hits.is_empty() {
            return Err(format!("FAIL [Gate 5/5b clean.efi]: {clean_audit:?}"));
        }
        let st_ok = inspect_efi_stack(&clean_efi, 4096)?;
        let st_fail = inspect_efi_stack(&clean_efi, 256)?;
        if !st_ok.violations.is_empty() || st_ok.entry_count == 0 || st_fail.violations.is_empty() {
            return Err(format!("FAIL [Gate 6 .pdata]: ok={st_ok:?} fail={st_fail:?}"));
        }
        println!(
            "PASS [7/8 Gates 5, 5b & 6] Caught {} SSE ops + 8 hardened SIMD/x87 + 6 banned priv + >4KB .kpti; clean.efi 0 hits, {} .pdata fn (max={}B), rejected 256B plant.",
            sse_audit.simd_hits.len(),
            st_ok.entry_count,
            st_ok.max_single_frame_bytes
        );
    }

    // -----------------------------------------------------------------------
    // 8. Rule E8 Wall Negative Control (`rustc -F unsafe-code` + Gate 2)
    // -----------------------------------------------------------------------
    {
        let e8_src = tdir.join("e8_plant.rs");
        let bad_core = "#![no_std]
pub fn sneak(p: *const u64) -> u64 { unsafe { *p } }
";
        fs::write(&e8_src, bad_core).map_err(|e| e.to_string())?;
        let empty_allow: BTreeSet<&str> = BTreeSet::new();
        let (tv, _) = scan_trust_str("e8_plant.rs", bad_core, true, true, &empty_allow);
        if tv.is_empty() {
            return Err("FAIL [Rule E8 Gate 2 plant]: unsafe in safe core was NOT caught!".into());
        }
        let e8_out = tdir.join("libe8_plant.rlib");
        let e8_args: Vec<String> = vec![
            "--sysroot".into(), lock.sysroot_dir.to_string_lossy().into_owned(),
            "--edition".into(), "2021".into(),
            "--crate-type=rlib".into(),
            "-F".into(), "unsafe-code".into(),
            e8_src.to_string_lossy().into_owned(),
            "-o".into(), e8_out.to_string_lossy().into_owned(),
        ];
        let p_e8 = run_command_with_timeout(
            &lock.rustc_exe()?.path,
            &e8_args,
            None,
            &[("RUSTUP_TOOLCHAIN", &lock.toolchain_name)],
            Duration::from_secs(30),
        )?;
        if p_e8.exit_code == Some(0) {
            return Err("FAIL [Rule E8 rustc -F unsafe-code plant]: unsafe compiled!".into());
        }
        println!(
            "PASS [8/9 Rule E8 Wall Negative Control] Both `rustc -F unsafe-code` and Gate 2 rejected planted `unsafe` in safe core."
        );
    }

    // -----------------------------------------------------------------------
    // 9. Gate 2b — Real OS-Crate Anti-Vacuity Canary & Real Spec-Mutation Suite
    // -----------------------------------------------------------------------
    {
        let mut_dir = tdir.join("gate2b");
        fs::create_dir_all(&mut_dir).map_err(|e| e.to_string())?;
        let ecs_cache = root.join("out").join("ecs-cache");
        let os_out = mut_dir.join("os_out");
        let verified_dir = root.join("verified");

        // 9a. Prove/restore the REAL OS crates (`boot_guards`, `cap_pt`, `validator`, `sched`,
        // `block_ir`, `block_emit`, `system_isolation`) via the shared ECS cache, then verify
        // a cross-crate `assert(false)` canary importing them!
        let base_crates: [(&str, usize, &[&str]); 12] = [
            ("boot_guards", 155, &[]),
            ("ptable", 55, &[]),
            ("slots", 5, &[]),
            ("cap_pt", 53, &[]),
            ("vtd", 130, &[]),
            ("sha256", 30, &[]),
            ("validator", 88, &["sha256"]),
            ("sched", 35, &["sha256", "validator"]),
            ("sys_gov", 10, &["cap_pt", "sha256", "validator", "sched"]),
            ("block_ir", 180, &[]),
            ("block_emit", 130, &["block_ir", "validator"]),
            ("system_isolation", 70, &["cap_pt", "sha256", "validator", "sched", "sys_gov", "block_ir", "block_emit"]),
        ];
        for (cname, min_v, deps) in base_crates {
            let imp: Vec<(String, PathBuf, Option<PathBuf>)> = deps
                .iter()
                .map(|d| {
                    (
                        (*d).to_string(),
                        os_out.join(format!("{d}.vir")),
                        Some(os_out.join(format!("lib{d}.rlib"))),
                    )
                })
                .collect();
            let rb = prove_verus_crate(
                lock,
                "core",
                cname,
                &verified_dir.join(format!("{cname}.rs")),
                &os_out,
                &ecs_cache,
                &imp,
                true,
                true,
                min_v,
                Duration::from_secs(120),
            )?;
            if !rb.ok {
                return Err(format!("FAIL [Gate 2b real OS crate {cname}]: {}", rb.log));
            }
        }

        let canary_rs = mut_dir.join("g2b_real_canary.rs");
        fs::write(
            &canary_rs,
            concat!(
                "#![no_std]\n",
                "extern crate boot_guards;\n",
                "extern crate cap_pt;\n",
                "extern crate sha256;\n",
                "extern crate validator;\n",
                "extern crate sched;\n",
                "extern crate sys_gov;\n",
                "extern crate system_isolation;\n",
                "use vstd::prelude::*;\n",
                "verus! {\n",
                "pub proof fn real_os_cross_crate_canary() {\n",
                "    let _ = boot_guards::SPEC_CTRL_RRSBA_DIS_S;\n",
                "    let _ = cap_pt::PTE_XD;\n",
                "    let _ = sha256::MAX_SHA256_MSG_LEN;\n",
                "    let _ = sched::MAX_SCHED_DOMAINS;\n",
                "    let _ = sys_gov::MAX_GOV_DOMAINS;\n",
                "    let _ = system_isolation::MAX_SYS_DOMAINS;\n",
                "    assert(false);\n",
                "}\n",
                "}\n"
            ),
        )
        .map_err(|e| e.to_string())?;
        let canary_imp: Vec<(String, PathBuf, Option<PathBuf>)> = base_crates
            .iter()
            .map(|(cname, _, _)| {
                (
                    (*cname).to_string(),
                    os_out.join(format!("{cname}.vir")),
                    Some(os_out.join(format!("lib{cname}.rlib"))),
                )
            })
            .collect();
        let rc = prove_verus_crate(
            lock,
            "core",
            "g2b_real_canary",
            &canary_rs,
            &mut_dir.join("canary_out"),
            &mut_dir.join("vcache"),
            &canary_imp,
            false,
            false,
            1,
            Duration::from_secs(90),
        )?;
        if rc.ok || rc.error_count == 0 || !rc.log.contains("verification results::") {
            return Err(format!(
                "FAIL [Gate 2b real OS cross-crate assert(false) canary]: ok={} errors={}\n{}",
                rc.ok, rc.error_count, rc.log
            ));
        }

        // 9b. Three targeted spec-mutation negative controls directly against temp copies of the
        // REAL `verified/boot_guards.rs`, `verified/cap_pt.rs`, and `verified/sched.rs`!
        let real_mutants: [(&str, &str, &str, &str, &[&str]); 4] = [
            (
                "mut_real_boot_guards_rrsba_bit5",
                "boot_guards.rs",
                "let b_rrsba: u64 = if has_rrsba_ctrl { SPEC_CTRL_RRSBA_DIS_S } else { 0u64 };",
                "let b_rrsba: u64 = if has_rrsba_ctrl { SPEC_CTRL_RRSBA_DIS_U } else { 0u64 };",
                &[],
            ),
            (
                "mut_real_cap_pt_wx_usercode",
                "cap_pt.rs",
                "FrameType::UserCode { dom: d } => {\n                if d == dom {\n                    Rights {\n                        present: true, user: true, writable: false, executable: true,",
                "FrameType::UserCode { dom: d } => {\n                if d == dom {\n                    Rights {\n                        present: true, user: true, writable: true, executable: true,",
                &[],
            ),
            (
                "mut_real_sched_drop_torn_barrier",
                "sched.rs",
                "if dep.running || dep.torn || dep.quarantined || !dep.has_committed || dep.clean_beat != self.current_beat {",
                "if dep.running || dep.quarantined || !dep.has_committed || dep.clean_beat != self.current_beat {",
                &["sha256", "validator"],
            ),
            (
                "mut_real_sched_drop_sha256_distinct",
                "sched.rs",
                "            || !swap_sha256.is_nonzero()\n            || swap_sha256.eq_digest(&e.admitted_sha256)",
                "            || !swap_sha256.is_nonzero()",
                &["sha256", "validator"],
            ),
        ];
        let mut_cache = mut_dir.join("mut_cache");
        for (mname, src_file, needle, replacement, deps) in real_mutants {
            let orig = fs::read_to_string(verified_dir.join(src_file))
                .map_err(|e| format!("failed reading verified/{src_file}: {e}"))?;
            let orig_norm = orig.replace("\r\n", "\n");
            if !orig_norm.contains(needle) {
                return Err(format!(
                    "FAIL [Gate 2b mutant {mname}]: anchor not found in verified/{src_file}!"
                ));
            }
            let mutated = orig_norm.replacen(needle, replacement, 1);
            let mp = mut_dir.join(format!("{mname}.rs"));
            fs::write(&mp, mutated).map_err(|e| e.to_string())?;
            let imp: Vec<(String, PathBuf, Option<PathBuf>)> = deps
                .iter()
                .map(|d| {
                    (
                        (*d).to_string(),
                        os_out.join(format!("{d}.vir")),
                        Some(os_out.join(format!("lib{d}.rlib"))),
                    )
                })
                .collect();
            let rm = prove_verus_crate(
                lock,
                "core",
                mname,
                &mp,
                &mut_dir.join(format!("{mname}_out")),
                &mut_cache,
                &imp,
                false,
                false,
                1,
                Duration::from_secs(120),
            )?;
            if rm.ok || rm.error_count == 0 || !rm.log.contains("verification results::") {
                return Err(format!(
                    "FAIL [Gate 2b real spec mutant {mname}]: NOT REJECTED BY SMT! ok={} errors={}\n{}",
                    rm.ok, rm.error_count, rm.log
                ));
            }
        }
        // 9c. Runtime execution of the verified 3-domain non-vacuity witness (`system_isolation`):
        // proves `prove_three_domain_witness_non_vacuous()` returns `true` and runs two beats of
        // `build_witness_three_domain_system(0x1111)` vs `(0x9999)` with divergent outcomes on Domain 2!
        let wit_rs = mut_dir.join("witness_exec.rs");
        let wit_exe = mut_dir.join("witness_exec.exe");
        let wit_src = r#"extern crate system_isolation;
extern crate sys_gov;
extern crate sha256;
extern crate validator;
extern crate sched;
fn main() {
    // Phase 3 Track 2: FIPS 180-4 SHA-256 NIST vector verification at runtime
    assert!(sha256::verify_nist_sha256_vectors());
    // Phase 3 Track 1: KernelSystemGovernor live registration, channel enforcement & SHA-256 swap check
    let mut ls0 = validator::LiveSwapSlot::new();
    let mut ls1 = validator::LiveSwapSlot::new();
    assert!(ls0.try_admit_and_swap(&[0x0F, 0x0B], 8, false).is_ok());
    assert!(ls1.try_admit_and_swap(&[0x90, 0x0F, 0x0B], 8, false).is_ok());
    let mut gov = sys_gov::KernelSystemGovernor::new(1000);
    assert!(gov.is_armed());
    assert!(matches!(gov.register_hw_domain(500, 1u64 << 1, 1u8 << 0, &ls0), Ok(0)));
    assert!(matches!(gov.register_hw_domain(500, 0, 1u8 << 2, &ls1), Err(sys_gov::GovErr::UnauthorizedChannel)));
    assert!(matches!(gov.register_hw_domain(500, 0, (1u8 << 0) | (1u8 << 1), &ls1), Ok(1)));
    assert_eq!(gov.begin_beat(), Some(1));
    assert!(!gov.can_dispatch(1));
    assert!(matches!(gov.start_hw_slot(0), Ok(500)));
    assert!(matches!(gov.finish_hw_slot(0, 10, 0, sched::SlotExitKind::CleanUd2), Ok(sched::SlotVerdict::CommittedClean)));
    assert!(gov.can_dispatch(1));
    // Phase 3 RT4-05 exec-to-proof T7 refinement coupling witness
    assert!(system_isolation::verify_governor_t7_coupling_witness());
    // Phase 2 non-vacuity 3-domain witness execution
    assert!(system_isolation::prove_three_domain_witness_non_vacuous());
    let mut s1 = system_isolation::build_witness_three_domain_system(0x1111).expect("s1");
    let mut s2 = system_isolation::build_witness_three_domain_system(0x9999).expect("s2");
    assert_eq!(s1.get_cell(2, 0), Some(0x1111));
    assert_eq!(s2.get_cell(2, 0), Some(0x9999));
    // Beat 1: Domain 2 commits cleanly in s1, faults (torn) in s2.
    assert_eq!(s1.begin_beat(), Some(1));
    assert_eq!(s2.begin_beat(), Some(1));
    assert!(s1.step_domain_exec(0, 10, 0, sched::SlotExitKind::CleanUd2).is_ok());
    assert!(s2.step_domain_exec(0, 10, 0, sched::SlotExitKind::CleanUd2).is_ok());
    assert!(s1.step_domain_exec(1, 10, 0, sched::SlotExitKind::CleanUd2).is_ok());
    assert!(s2.step_domain_exec(1, 10, 0, sched::SlotExitKind::CleanUd2).is_ok());
    assert!(s1.step_domain_exec(2, 10, 0, sched::SlotExitKind::CleanUd2).is_ok());
    assert!(s2.step_domain_exec(2, 999, 0, sched::SlotExitKind::Faulted).is_ok());
    assert_eq!(s1.get_cell(1, 0), Some(43));
    assert_eq!(s2.get_cell(1, 0), Some(43));
    // Reset torn Domain 2 in s2, then run Beat 2.
    assert!(s2.reset_torn_column(2));
    assert_eq!(s1.begin_beat(), Some(2));
    assert_eq!(s2.begin_beat(), Some(2));
    assert!(s1.step_domain_exec(0, 10, 0, sched::SlotExitKind::CleanUd2).is_ok());
    assert!(s2.step_domain_exec(0, 10, 0, sched::SlotExitKind::CleanUd2).is_ok());
    assert!(s1.step_domain_exec(1, 10, 0, sched::SlotExitKind::CleanUd2).is_ok());
    assert!(s2.step_domain_exec(1, 10, 0, sched::SlotExitKind::CleanUd2).is_ok());
    assert_eq!(s1.get_cell(1, 0), Some(43));
    assert_eq!(s2.get_cell(1, 0), Some(43));

    // Daybreak #3 Finding #4 remediation test: checksum-valid MADTs of length 36..=43 MUST be rejected
    for short_len in 36usize..=43usize {
        assert!(!vtd::validate_madt_bounds(short_len), "MADT length {} must be rejected", short_len);
    }
    assert!(vtd::validate_madt_bounds(44));
    assert!(vtd::validate_madt_bounds(128));
    assert!(!vtd::validate_dmar_bounds(47));
    assert!(vtd::validate_dmar_bounds(48));
    assert!(!vtd::validate_mcfg_bounds(43));
    assert!(!vtd::validate_mcfg_bounds(50));
    assert!(vtd::validate_mcfg_bounds(60));

    // Daybreak #3 Finding #1 remediation test: DMAR topology requester-coverage admission
    let igpu = vtd::DmarDrhdDesc { reg_base: 0xfed9_0000, seg: 0, incl_all: false, igpu_only_scope: true, explicit_scope_covers_all_ecam: false };
    let all0 = vtd::DmarDrhdDesc { reg_base: 0xfed9_1000, seg: 0, incl_all: true, igpu_only_scope: false, explicit_scope_covers_all_ecam: false };
    let exp_ok = vtd::DmarDrhdDesc { reg_base: 0xfed9_0000, seg: 0, incl_all: false, igpu_only_scope: false, explicit_scope_covers_all_ecam: true };
    let zero = vtd::DmarDrhdDesc { reg_base: 0, seg: 0, incl_all: false, igpu_only_scope: false, explicit_scope_covers_all_ecam: false };
    let narrow_other = vtd::DmarDrhdDesc { reg_base: 0xfed9_2000, seg: 0, incl_all: false, igpu_only_scope: false, explicit_scope_covers_all_ecam: false };
    let seg1_all = vtd::DmarDrhdDesc { reg_base: 0xfed9_1000, seg: 1, incl_all: true, igpu_only_scope: false, explicit_scope_covers_all_ecam: false };
    // Valid bare-metal 2-unit topology (either order)
    assert!(vtd::admit_dmar_topology(2, igpu, all0, 0, false));
    assert!(vtd::admit_dmar_topology(2, all0, igpu, 0, false));
    // Valid QEMU 1-unit INCLUDE_PCI_ALL or exhaustively ECAM-verified explicit-scope topology
    assert!(vtd::admit_dmar_topology(1, all0, zero, 0, true));
    assert!(vtd::admit_dmar_topology(1, exp_ok, zero, 0, true));
    // Rejected: bare-metal 1-unit without iGPU DRHD or explicit-scope-only
    assert!(!vtd::admit_dmar_topology(1, all0, zero, 0, false));
    assert!(!vtd::admit_dmar_topology(1, exp_ok, zero, 0, false));
    // Rejected: narrow non-iGPU DRHD without INCLUDE_PCI_ALL / full ECAM coverage
    assert!(!vtd::admit_dmar_topology(1, narrow_other, zero, 0, true));
    assert!(!vtd::admit_dmar_topology(2, igpu, narrow_other, 0, false));
    // Bus-0 PCI Endpoint device-scope bitmap witness
    assert!(vtd::dmar_bus0_scope_contains(1u64 | (1u64 << 8), 0, 0, 0, 0, 1, 0));
    assert!(!vtd::dmar_bus0_scope_contains(1u64 | (1u64 << 8), 0, 0, 0, 0, 2, 0));
    assert!(!vtd::dmar_bus0_scope_contains(!0u64, !0u64, !0u64, !0u64, 1, 0, 0));
    // Rejected: non-zero DRHD segment or non-zero MCFG segment
    assert!(!vtd::admit_dmar_topology(2, igpu, seg1_all, 0, false));
    assert!(!vtd::admit_dmar_topology(2, igpu, all0, 1, false));
    // Rejected: duplicate register bases
    let all_dup = vtd::DmarDrhdDesc { reg_base: 0xfed9_0000, seg: 0, incl_all: true, igpu_only_scope: false, explicit_scope_covers_all_ecam: false };
    assert!(!vtd::admit_dmar_topology(2, igpu, all_dup, 0, false));
}
"#;
        fs::write(&wit_rs, wit_src).map_err(|e| e.to_string())?;
        let wit_args: Vec<String> = vec![
            "--sysroot".into(),
            lock.sysroot_dir.to_string_lossy().into_owned(),
            "--edition".into(),
            "2021".into(),
            "--extern".into(),
            format!("vtd={}", os_out.join("libvtd.rlib").display()),
            "-C".into(),
            "panic=abort".into(),
            "--extern".into(),
            format!("system_isolation={}", os_out.join("libsystem_isolation.rlib").display()),
            "--extern".into(),
            format!("sys_gov={}", os_out.join("libsys_gov.rlib").display()),
            "--extern".into(),
            format!("sha256={}", os_out.join("libsha256.rlib").display()),
            "--extern".into(),
            format!("validator={}", os_out.join("libvalidator.rlib").display()),
            "--extern".into(),
            format!("sched={}", os_out.join("libsched.rlib").display()),
            "-L".into(),
            format!("dependency={}", os_out.display()),
            "-L".into(),
            format!("dependency={}", lock.verus_core_dir.display()),
            wit_rs.to_string_lossy().into_owned(),
            "-o".into(),
            wit_exe.to_string_lossy().into_owned(),
        ];
        let wit_build = run_command_with_timeout(
            &lock.rustc_exe()?.path,
            &wit_args,
            None,
            &[("RUSTUP_TOOLCHAIN", &lock.toolchain_name)],
            Duration::from_secs(30),
        )?;
        if wit_build.exit_code != Some(0) {
            return Err(format!(
                "FAIL [Gate 2b witness runner compile]: {}{}",
                wit_build.stdout, wit_build.stderr
            ));
        }
        let wit_run = run_command_with_timeout(
            &wit_exe,
            &[],
            None,
            &[],
            Duration::from_secs(15),
        )?;
        if wit_run.exit_code != Some(0) {
            return Err(format!(
                "FAIL [Gate 2b witness runner exec]: {}{}",
                wit_run.stdout, wit_run.stderr
            ));
        }
        println!(
            "PASS [9/9 Gate 2b Real OS-Crate Anti-Vacuity, Spec-Mutation & Runtime Witness] Cross-crate assert(false) canary (all 12 real OS .vir crates) + 4 REAL OS-crate mutants (boot_guards RRSBA bit5, cap_pt W^X, sched torn-barrier, sched SHA-256 distinctness) rejected by Verus SMT + SHA-256 NIST + KernelSystemGovernor + 3-domain witness executed at runtime."
        );
    }

    Ok(())
}
