//! Original wide-arithmetic reference, compiled only for tests.
use super::*;
pub fn literal(s: &str) -> Result<(i64, Option<Ty>)> {
    if let Some((whole, frac)) = s.trim_start_matches('-').split_once('.') {
        ensure(
            !frac.is_empty() && frac.len() <= 9 && frac.bytes().all(|b| b.is_ascii_digit()),
            "q16 fraction",
        )?;
        let den = 10i128.pow(frac.len() as u32);
        let n = whole.parse::<u64>().map_err(|_| "q16 whole")? as i128 * den
            + frac.parse::<i128>().map_err(|_| "fraction")?;
        let signed = (n * 65536 + den / 2) / den * if s.starts_with('-') { -1 } else { 1 };
        Ok((
            i64::try_from(signed).map_err(|_| "q16 overflow")?,
            Some(Fixed),
        ))
    } else {
        Ok((s.parse().map_err(|_| format!("unknown value {s}"))?, None))
    }
}
