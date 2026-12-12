# CreateOS Duet 5 V5 — Live Hardware Log

Captured directly from `/sys/fs/pstore/console-ramoops-0` (byte-identical to `/sys/fs/pstore/pmsg-ramoops-0`, `3,372` bytes) after a 100% hands-free bare-metal boot on a Lenovo IdeaPad Chromebook Duet 5 (`Homestar`, Qualcomm Snapdragon 7c Gen 2 `sc7180`).

- Signed image SHA-256: `186ff693cb5b2015305ec47f922e5d3fd43b1e8e02a5de94f854bad30501596f` (`229,376` bytes)
- Target: `aarch64-unknown-none-softfloat` (`0` SIMD/FP/SVE instructions, `0` relocations)
- Timer frequency: `19,200,000 Hz` (`19,200` ticks/ms)

## Summary of Measured Real-Silicon Results
- **GICv3 + `sc7180` Custom Timer PPI `INTID 18` (`0x12`):** `gic_handoff_ok=1`, `GICD=0x17a00000`, `GICR=0x17a60000` (`aff=0`), `gicd_ctlr=0x12`, `icc_sre=0x7`.
- **100 Hz Timer Proof (`20` ticks):** `191,954..192,000` ticks (`9.9976..10.0000 ms`, **`2.40 µs` jitter**), `irq_ok=1`.
- **Total Hardware Interrupts:** **`933`** (`600` delivered during live 60 Hz OLED animation), **`0` spurious, `0` unexpected, `0` missed**, `irq_shutdown_ok=1`.
- **Live 60 Hz Animated OLED Rendering (`CREATEOS V5`):** **`360 / 360` frames** in `5.9971 s` (`60.029 FPS`), **`0` missed vblanks, `0` late draws**, every frame completed by **scanline `6` of `1080`** (`anim_end_line_max=6`), draw time `72.50 µs` min / `74.40 µs` avg / **`76.61 µs` max** (`0.460%` of 60 Hz frame).
- **OLED Hold:** `408` frames in `6.80000 s` = **`60.000 Hz`** (`hold_58_to_62hz=1`), clean shutdown (`SCTLR_EL1` `0x30d81805 -> 0x30d00800`), `v5_result=sequence_complete`, `CREATEOS_DUET5_V5_RETURN`.

## Verbatim `console-ramoops-0`

```text
=== CREATEOS DUET5 DISPLAY V5 ===
platform=homestar-duet5
load_base=0x0000000080000000
fdt_pa=0x00000000f0000000 fdt_valid=1 fdt_magic=0x00000000d00dfeed fdt_size=165767
entry_el=2 current_el=1 el2_to_el1_ok=1
sctlr_el2=0x0000000030c51838 sctlr_el1=0x0000000030d00800
midr_el1=0x0000000051df805e mpidr_el1=0x0000000081000000
cntfrq_hz=19200000 cntpct_t0=634006608
gic_handoff_ok=0x0000000000000001
nodes=0x00000000000003d8
panel_tree_match=0x0000000000000001
stage=board_checked
cb_addr=0x00000000ffec5000
cb_fb=0x0000000000000000
pitch=0x0000000000001e00
stage=probe_display
source=0x00000000fd617000
stride=0x0000000000001e00
size=0x0000000004380780
timing.in=0x0000000000000000
dsi.in=0x0000000000000000
ticks=0x0000000025db45fc
el.cfg=0x0000000000000200
vcc.cfg=0x0000000000000200
el.in=0x0000000000000000
vcc.in=0x0000000000000003
bridge.vdd=0x0000000000000003
bridge.pdn=0x0000000000000003
bridge.resetn=0x0000000000000003
ticks=0x0000000025dba0e5
sctlr_before=0x0000000030d00800
stage=enable_mmu
ro_start=0x000000008000a000
rw_start=0x000000008000b000
stack_guard=0x0000000080027000
image_end=0x0000000080038000
preflight_wx=1
sctlr_on=0x0000000030d81805
mair=0x000000000044ff00
tcr=0x0000000080a03520
ttbr0=0x000000008000d000
wx_audit=1
at_audit=0x0000000000000001
stage=irq_proof
irq_wait=bounded_poll
irq_proof_ticks=0x00000000003a980c
gicd_base=0x0000000017a00000
gicr_base=0x0000000017a60000
gicr_matched=0x0000000017a60000
gicr_aff=0x0000000000000000
timer_intid=0x0000000000000012
irq_period_ticks=0x000000000002ee00
irq_count=0x0000000000000014
irq_spurious=0x0000000000000000
irq_unexpected=0x0000000000000000
irq_missed=0x0000000000000000
irq_min_ticks=0x000000000002edd2
irq_max_ticks=0x000000000002ee00
irq_total_ticks=0x000000000037a9d2
wfi_wakeups=0x0000000000000000
irq_ok=1
gicd_ctlr=0x0000000000000012
gicr_waker=0x0000000000000000
gicr_typer=0x0000000000000021
icc_sre=0x0000000000000007
cntp_ctl=0x0000000000000001
stage=irq_verified
pixels_read_back=0x0000000000000001
ticks=0x000000002628a24e
vcc.off=0x0000000000000000
vcc.on=0x0000000000000003
ticks=0x00000000279fa339
count.in=0x0000000000000000
dsi.out=0x00000000000001f3
timing.out=0x0000000000000001
count.out=0x0000000000000000
flush.out=0x0000000000000000
frame=0x000000000000070e
line=0x00000000000000df
ticks=0x0000000027c2ccb7
el.on=0x0000000000000003
frame=0x000000000000071a
line=0x00000000000000df
ticks=0x0000000027fd659e
anim_frames=0x0000000000000168
anim_missed_vblanks=0x0000000000000000
anim_late_draws=0x0000000000000000
anim_end_line_max=0x0000000000000006
anim_draw_min_ticks=0x0000000000000570
anim_draw_max_ticks=0x00000000000005bf
anim_draw_total_ticks=0x000000000007d8c8
anim_irq_count=0x0000000000000258
anim_ticks=0x0000000006dcf466
anim_timeout=0x0000000000000000
anim_ok=0x0000000000000001
frame=0x00000000000008b2
line=0x00000000000000c6
hold_frames=0x0000000000000198
hold_ticks=0x0000000007c83001
hold_58_to_62hz=0x0000000000000001
ticks=0x000000002fc595b2
sctlr_before_teardown=0x0000000030d81805
irq_shutdown_ok=0x0000000000000001
irqs_masked=0x0000000000000001
irq_final_count=0x00000000000003a5
irq_final_spurious=0x0000000000000000
irq_final_unexpected=0x0000000000000000
irq_final_missed=0x0000000000000000
sctlr_off=0x0000000030d00800
v5_result=sequence_complete
visible=external_check_required
elapsed_ticks=0x000000000ad15323
CREATEOS_DUET5_V5_RETURN
```
