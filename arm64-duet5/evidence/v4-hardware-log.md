# CreateOS Duet 5 V4 — Live Hardware Log

Captured directly from `/sys/fs/pstore/console-ramoops-0` (byte-identical to `/sys/fs/pstore/pmsg-ramoops-0`, `2,376` bytes) after a hands-free bare-metal boot on a Lenovo IdeaPad Chromebook Duet 5 (`Homestar`, Qualcomm Snapdragon 7c Gen 2 `sc7180`).

- Signed image SHA-256: `5eb2b9fc1535d8942ff9e3376dd7faef2fd7bb21803dc06b342496ac3e01cca5` (`217,088` bytes)
- Target: `aarch64-unknown-none-softfloat` (`0` SIMD/FP/SVE instructions, `0` relocations)
- Timer frequency: `19,200,000 Hz` (`19,200` ticks/ms)

## Verbatim `console-ramoops-0`

```text
=== CREATEOS DUET5 DISPLAY V4 ===
platform=homestar-duet5
load_base=0x0000000080000000
fdt_pa=0x00000000f0000000 fdt_valid=1 fdt_magic=0x00000000d00dfeed fdt_size=165767
entry_el=2 current_el=1 el2_to_el1_ok=1
sctlr_el2=0x0000000030c51838 sctlr_el1=0x0000000030d00800
midr_el1=0x0000000051df805e mpidr_el1=0x0000000081000000
cntfrq_hz=19200000 cntpct_t0=634393964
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
ticks=0x0000000025e1112d
el.cfg=0x0000000000000200
vcc.cfg=0x0000000000000200
el.in=0x0000000000000000
vcc.in=0x0000000000000003
bridge.vdd=0x0000000000000003
bridge.pdn=0x0000000000000003
bridge.resetn=0x0000000000000003
ticks=0x0000000025e166d6
sctlr_before=0x0000000030d00800
benchmark_buffer=0x00000000fd617000
fill_mmu_off_ticks=0x000000000020c906
stage=enable_mmu
ro_start=0x0000000080007000
rw_start=0x0000000080008000
stack_guard=0x0000000080023000
image_end=0x0000000080034000
preflight_wx=1
sctlr_on=0x0000000030d81805
mair=0x000000000044ff00
tcr=0x0000000080a03520
ttbr0=0x0000000080009000
wx_audit=1
at_audit=0x0000000000000001
stage=bench_nc
fill_mmu_nc_ticks=0x0000000000007412
dirty64_min_ticks=0x00000000000000de
dirty64_max_ticks=0x00000000000000e2
dirty64_total_ticks=0x0000000000003414
dirty64_iterations=0x000000000000003c
budget60_ticks=0x000000000004e200
sctlr_after_bench=0x0000000030d81805
bench_verified=1
pixels_read_back=0x0000000000000001
ticks=0x0000000026d192c0
vcc.off=0x0000000000000000
vcc.on=0x0000000000000003
ticks=0x000000002848937f
count.in=0x0000000000000000
dsi.out=0x00000000000001f3
timing.out=0x0000000000000001
count.out=0x0000000000000000
flush.out=0x0000000000000000
frame=0x000000000000070f
line=0x00000000000000df
ticks=0x00000000286bbce6
el.on=0x0000000000000003
frame=0x000000000000071b
line=0x00000000000000df
ticks=0x0000000028a655b5
frame=0x00000000000008b3
line=0x00000000000000c7
hold_frames=0x0000000000000198
hold_ticks=0x0000000007c830ba
hold_58_to_62hz=0x0000000000000001
ticks=0x00000000306e8682
sctlr_off=0x0000000030d00800
v4_result=sequence_complete
visible=external_check_required
elapsed_ticks=0x000000000b7459a7
CREATEOS_DUET5_V4_RETURN
```
