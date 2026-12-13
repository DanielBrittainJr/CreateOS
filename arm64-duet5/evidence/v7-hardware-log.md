# CreateOS V7 — Verbatim Real-Hardware Log (Lenovo IdeaPad Duet 5, Snapdragon 7c Gen 2)

Captured live from `/sys/fs/pstore/console-ramoops-0` on December 12, 2026 (`console-ramoops-0` and `pmsg-ramoops-0` verified byte-identical, `5,160` bytes each) after a 100% hands-free USB `KernelB` auto-boot and automatic `PSCI_SYSTEM_RESET2` warm return to ChromeOS.

- **Signed `.kpart` SHA-256:** `f14fa553820b75c77f885736ab6d7dd2c414611f0bccb92b86d909d01c651db1` (`237,568` bytes)
- **Visual OLED confirmation:** 4 live 1080p webcam frames showing `CREATEOS V7`, all 4 green containment badges (`KMEM`, `FB/IO`, `W^X`, `SYSREG`), and the isolated `EL0 CANVAS` tracing its glowing Lissajous curve and progress bar smoothly to 100%.

## Summary Metrics (`CNTFRQ_EL0 = 19,200,000 Hz`)
- **Dual-privilege hardware `AT S1E1R/W` + `AT S1E0R/W` + W^X audit:** `wx_audit=1`, `at_audit=1`, `cntkctl=0`
- **GICv3 `INTID 18` 100 Hz timer proof:** `20/20` IRQs (`2.40 µs` jitter), `934` total IRQs (`0` spurious, `0` unexpected, `0` missed)
- **`SVC #0` syscall latency (`64` round-trips):** `104.2 ns` min (`2` ticks), **`177.4 ns` avg** (`3.41` ticks), `1.82 µs` max (`35` ticks), exit `0x5a`
- **4/4 hardware break-out attacks contained (`faults_contained=4`, `isolation_ok=1`):**
  - `rogue_kread` (`0x80000000`) -> `EC=0x24`, `ESR=0x9200000f`, `FAR=0x80000000`
  - `rogue_mmio_fb` (`0xfd617000`) -> `EC=0x24`, `ESR=0x9200004f`, `FAR=0xfd617000`
  - `rogue_wx_exec` (`0x8004e000`) -> `EC=0x20`, `ESR=0x8200000f`, `ELR=FAR=0x8004e000`
  - `rogue_priv_sysreg` (`mrs x0, sctlr_el1` at `0x8000d080`) -> `EC=0x00`, `ESR=0x02000000`, `ELR=0x8000d080`
- **Live unprivileged EL0 60 Hz OLED app:** `360/360` frames (`el0_app_exit=0`), `0` missed vblanks, `0` late draws, `anim_end_line_max=66`, `555.47–574.01 µs` (`558.71 µs` avg, `1.88 GB/s` net incl. readback) per 1 MiB `SYS_PRESENT`
- **Live EL0 timer preemption (`VBAR+0x480`):** `el0_irq_count=3`, `el0_stream_irqs=3`
- **OLED hold & clean teardown:** `408` frames in `6.8000 s` = `60.000 Hz`, `irq_shutdown_ok=1`, `sctlr_off=0x30d00800`, `v7_result=sequence_complete`, `9.475 s` total

## Verbatim `console-ramoops-0`

```text
=== CREATEOS DUET5 DISPLAY V7 ===
platform=homestar-duet5
load_base=0x0000000080000000
fdt_pa=0x00000000f0000000 fdt_valid=1 fdt_magic=0x00000000d00dfeed fdt_size=165767
entry_el=2 current_el=1 el2_to_el1_ok=1
sctlr_el2=0x0000000030c51838 sctlr_el1=0x0000000030d00800
midr_el1=0x0000000051df805e mpidr_el1=0x0000000081000000
cntfrq_hz=19200000 cntpct_t0=633828065
gic_handoff_ok=0x0000000000000001
psci_is_hvc=0x0000000000000000
topology_ok=0x0000000000000001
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
ticks=0x0000000025d8dd45
el.cfg=0x0000000000000200
vcc.cfg=0x0000000000000200
el.in=0x0000000000000000
vcc.in=0x0000000000000003
bridge.vdd=0x0000000000000003
bridge.pdn=0x0000000000000003
bridge.resetn=0x0000000000000003
ticks=0x0000000025d94383
sctlr_before=0x0000000030d00800
stage=enable_mmu
ro_start=0x000000008000e000
rw_start=0x000000008000f000
stack_guard=0x000000008002c000
image_end=0x000000008014e000
preflight_wx=1
user_text=0x000000008000d000
user_guard=0x000000008003d000
user_canvas=0x000000008004e000
sctlr_on=0x0000000030d81805
mair=0x000000000044ff00
tcr=0x0000000080a03520
ttbr0=0x0000000080011000
wx_audit=1
cntkctl=0x0000000000000000
at_ktext=0x0000000000000001
at_kro=0x0000000000000001
at_krw=0x0000000000000003
at_tables=0x0000000000000001
at_kguard=0x0000000000000000
at_kstack=0x0000000000000003
at_utext=0x0000000000000005
at_uguard=0x0000000000000000
at_ustack=0x000000000000000f
at_canvas=0x000000000000000f
at_canvas_end=0x000000000000000f
at_fb=0x0000000000000003
at_fb_end=0x0000000000000003
at_oled=0x0000000000000003
at_ramoops=0x0000000000000003
at_pmsg=0x0000000000000003
at_fdt=0x0000000000000003
at_coreboot=0x0000000000000003
at_mmio=0x0000000000000003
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
svc_count=0x0000000000000040
svc_min_ticks=0x0000000000000002
svc_max_ticks=0x0000000000000023
svc_total_ticks=0x00000000000000da
svc_exit_code=0x000000000000005a
svc_ok=0x0000000000000001
probe=rogue_kread
ec=0x0000000000000024
iss=0x000000000000000f
esr=0x000000009200000f
elr=0x000000008000d044
far=0x0000000080000000
contained=0x0000000000000001
probe=rogue_mmio_fb
ec=0x0000000000000024
iss=0x000000000000004f
esr=0x000000009200004f
elr=0x000000008000d058
far=0x00000000fd617000
contained=0x0000000000000001
probe=rogue_wx_exec
ec=0x0000000000000020
iss=0x000000000000000f
esr=0x000000008200000f
elr=0x000000008004e000
far=0x000000008004e000
contained=0x0000000000000001
probe=rogue_priv_sysreg
ec=0x0000000000000000
iss=0x0000000000000000
esr=0x0000000002000000
elr=0x000000008000d080
far=0x0000000000000000
contained=0x0000000000000001
faults_contained=0x0000000000000004
isolation_mask=0x000000000000000f
isolation_ok=0x0000000000000001
chrome_sample=0x00000000ff040e14
pixels_read_back=0x0000000000000001
ticks=0x00000000262c8a5b
vcc.off=0x0000000000000000
vcc.on=0x0000000000000003
ticks=0x0000000027a38b9f
count.in=0x0000000000000000
dsi.out=0x00000000000001f3
timing.out=0x0000000000000001
count.out=0x0000000000000000
flush.out=0x0000000000000000
frame=0x000000000000070e
line=0x00000000000000df
ticks=0x0000000027c6b58d
el.on=0x0000000000000003
frame=0x000000000000071a
line=0x00000000000000df
ticks=0x0000000028014ee1
el0_app_exit=0x0000000000000000
el0_irq_count=0x0000000000000003
el0_stream_irqs=0x0000000000000003
anim_frames=0x0000000000000168
anim_missed_vblanks=0x0000000000000000
anim_late_draws=0x0000000000000000
anim_end_line_max=0x0000000000000042
present_min_ticks=0x00000000000029a9
present_max_ticks=0x0000000000002b0d
present_total_ticks=0x00000000003aed21
anim_irq_count=0x0000000000000258
anim_ticks=0x0000000006dd167c
anim_timeout=0x0000000000000000
anim_ok=0x0000000000000001
frame=0x00000000000008b2
line=0x00000000000000c7
hold_frames=0x0000000000000198
hold_ticks=0x0000000007c83000
hold_58_to_62hz=0x0000000000000001
ticks=0x000000002fc97f10
sctlr_before_teardown=0x0000000030d81805
irq_shutdown_ok=0x0000000000000001
irqs_masked=0x0000000000000001
irq_final_count=0x00000000000003a6
irq_final_spurious=0x0000000000000000
irq_final_unexpected=0x0000000000000000
irq_final_missed=0x0000000000000000
sctlr_off=0x0000000030d00800
v7_result=sequence_complete
visible=external_check_required
elapsed_ticks=0x000000000ad7fd2d
CREATEOS_DUET5_V7_RETURN
```
