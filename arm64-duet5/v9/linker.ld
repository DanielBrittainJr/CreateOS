ENTRY(_image_header)
SECTIONS {
    /* PC-relative image, offsets only. All permission changes are page boundaries. */
    . = 0;
    __image_start = .;
    .text.boot : ALIGN(4096) { KEEP(*(.text.boot.header)) KEEP(*(.text.boot)) }
    .text : ALIGN(4096) { *(.text .text.*) }
    . = ALIGN(4096);
    __user_a = .;
    .user_a_text : { KEEP(*(.user_a_text .user_a_text.*)) }
    . = ALIGN(4096);
    __user_b = .;
    .user_b_text : { KEEP(*(.user_b_text .user_b_text.*)) }
    . = ALIGN(4096);
    __ro_start = .;
    .rodata : { *(.rodata .rodata.*) }
    . = ALIGN(4096);
    __rw_start = .;
    .data : { *(.data .data.*) }
    .bss (NOLOAD) : ALIGN(4096) {
        __bss_start = .;
        *(.bss .bss.*) *(COMMON)
        . = ALIGN(4096);
        __shared_start = .;
        KEEP(*(.boot_tables))
        . = __shared_start + 0x16000;
        KEEP(*(.boot_map))
        . = ALIGN(4096);
        __shared_end = .;
        __bss_end = .;
    }
    .stacks (NOLOAD) : ALIGN(4096) {
        /* The exception vector must still have a stack on a guard-page fault. */
        . += 0x4000;
        __fault_top = .;
        __stack_guard = .;
        . += 0x1000;
        __stack_bottom = .;
        . += 0x10000;
        __stack_top = .;
        /* Same [16 KiB fault | 4 KiB invalid | 64 KiB normal] for slots 1..7. */
        . += 7 * 0x15000;
    }
    .processes (NOLOAD) : ALIGN(4096) {
        __guard_a = .; . += 0x1000;
        __stack_a = .; . += 0x8000;
        __secret_a = .; . += 0x1000;
        __canvas_a = .; . += 0x80000;
        __guard_b = .; . += 0x1000;
        __stack_b = .; . += 0x8000;
        __secret_b = .; . += 0x1000;
        __canvas_b = .; . += 0x80000;
    }
    __image_end = .;
    ASSERT(__user_a < __user_b && __user_b < __ro_start, "user entry pages missing")
    ASSERT(__image_end == __guard_a + 0x114000, "process layout")
    ASSERT((PER_CPU & 4095) == 0, "EL1 per-core alignment")
    __image_size = __image_end - __image_start;
    ASSERT(__image_size <= 0x200000, "V9 exceeds reserved image window")
    ASSERT(__rw_start > __ro_start && __ro_start > 0, "missing section")
    ASSERT((__stack_guard & 4095) == 0, "guard alignment")
    ASSERT(__guard_a == __stack_guard + 0xa4000, "per-core stack layout")
    ASSERT(__shared_end - __shared_start == 0x17000, "shared map size")
    ASSERT(__shared_end + 0x4000 == __stack_guard, "shared map placement")
    /DISCARD/ : { *(.comment*) *(.eh_frame*) *(.note*) }
}
