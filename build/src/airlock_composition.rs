//! Additional cross-crate theorem for the exact pool implementation. Its
//! published specs only describe success conditionally. Verify stronger
//! postconditions in a private directory, then import them into an otherwise
//! identical Airlock verifier run. Never link these artifacts into the kernel.
use super::*;

fn strengthen(src: &mut String, name: &str, obligations: &str) -> Result<(), String> {
    let span = function_range(src, name)?;
    let pos =
        span.start + src[span.clone()].find("ensures").ok_or("missing ensures")? + "ensures".len();
    src.insert_str(pos, obligations);
    Ok(())
}

pub(super) fn check(lock: &ToolLock, root: &Path, out: &Path) -> Result<(), String> {
    let private = out.join("airlock-composition");
    fs::create_dir_all(&private).map_err(|e| e.to_string())?;
    let source = |name: &str| {
        fs::read_to_string(root.join(format!("verified/{name}.rs")))
            .map(|s| s.replace("\r\n", "\n"))
            .map_err(|e| e.to_string())
    };
    let anchor = "pub closed spec fn initialized(self) -> bool { self.pool_id != 0 }";
    let mut pool=unique_patch(&source("huge_pool")?,anchor,&format!("{anchor}\n    pub closed spec fn has_generation(self) -> bool {{ self.generation < u64::MAX }}"))?;
    strengthen(
        &mut pool,
        "advance_check",
        r#"
            old(self).state_at(i) == (AirlockChecking {done_bytes:0}) && 0 < end <= HUGE_PAGE_BYTES ==> ok,
            final(self).has_generation() == old(self).has_generation(),
           "#,
    )?;
    strengthen(
        &mut pool,
        "publish_builtin",
        r#"
            old(self).has_generation() && old(self).state_at(i) is AirlockChecking
                && old(self).state_at(i)->AirlockChecking_done_bytes > 0 ==> ok,
            ok ==> old(self).has_generation(),
            ok ==> final(self).state_at(i)->PublishedRO_valid_bytes == old(self).state_at(i)->AirlockChecking_done_bytes,
           "#,
    )?;
    strengthen(
        &mut pool,
        "retire",
        r#"
            old(self).state_at(i) is AirlockChecking ==> ok,
           "#,
    )?;
    let mut pack = source("airlock_pack")?;
    strengthen(
        &mut pack,
        "finish_and_publish",
        r#"
            old(pool).state_at(self.index()) == (ChunkState::AirlockChecking {done_bytes:0})
              && self.index() < old(pool).size() && old(pool).zone_at(self.index()) == PoolZone::ProtectedPool
              ==> {
                &&& (r == Some(true)) == (self.matches_hash() && old(pool).has_generation())
                &&& (final(pool).state_at(self.index()) is PublishedRO) == (self.matches_hash() && old(pool).has_generation())
                &&& !self.matches_hash() ==> r == Some(false)
                &&& r != Some(true) ==> final(pool).state_at(self.index()) == (ChunkState::Scrubbing {done_4k:0})
                &&& r == Some(true) ==> final(pool).state_at(self.index())->PublishedRO_valid_bytes == self.tile().byte_len
              },"#,
    )?;
    let mut deps = Vec::new();
    for (name, src, export) in [("huge_pool", pool, true), ("airlock_pack", pack, false)] {
        let file = private.join(format!("{name}.rs"));
        fs::write(&file, src).map_err(|e| e.to_string())?;
        let run = prove_verus_crate_ex(
            lock,
            "core",
            name,
            &file,
            &private,
            &private.join("cache"),
            &deps,
            export,
            export,
            floor(name)?,
            Duration::from_secs(60),
            false,
            false,
            None,
        )?;
        if !run.ok {
            return Err(format!("Airlock composition {name}: {}", run.log));
        }
        println!(
            "[composition] {name} {} verified, {} errors",
            run.verified_count, run.error_count
        );
        if export {
            for dep in ["sha256", "sha256_stream", "huge_pool"] {
                let dir = if dep == "huge_pool" {
                    private.clone()
                } else {
                    out.join("verified")
                };
                deps.push((
                    dep.into(),
                    dir.join(format!("{dep}.vir")),
                    Some(dir.join(format!("lib{dep}.rlib"))),
                ));
            }
        }
    }
    println!("PASS [composition] fresh protected chunk, publish iff digest and length match and generation available, all other outcomes Scrubbing(0)");
    Ok(())
}
