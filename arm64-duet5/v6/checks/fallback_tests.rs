// Separately reconstruct the expected single-core fallback with seven inactive rows.
#[allow(dead_code)]
#[path = "../src/anim.rs"]
mod anim;
#[test]
fn fallback_pixels() {
    let mut data = Vec::with_capacity(1920 * 1080 * 3);
    for y in 0..1080 {
        for x in 0..1920 {
            let c = anim::pixel(x, y, 360, 1);
            if y >= 540 {
                assert_eq!(c, anim::pixel(x, y, 0, 1));
            }
            data.extend_from_slice(&c.to_be_bytes()[1..]);
        }
    }
    std::fs::write("out/fallback.rgb", data).unwrap();
}
