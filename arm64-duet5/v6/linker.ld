ENTRY(_image_header)
SECTIONS {
    /* PC-relative image, offsets only. All permission changes are page boundaries. */
    . = 0;
    __image_start = .;
    .text.boot : ALIGN(4096) { KEEP(*(.text.boot.header)) KEEP(*(.text.boot)) }
    .text : ALIGN(4096) { *(.text .text.*) }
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
    __image_end = .;
    __image_size = __image_end - __image_start;
    ASSERT(__image_size <= 0x200000, "V6 exceeds reserved image window")
    ASSERT(__rw_start > __ro_start && __ro_start > 0, "missing section")
    ASSERT((__stack_guard & 4095) == 0, "guard alignment")
    ASSERT(__image_end == __stack_guard + 0xa4000, "per-core stack layout")
    ASSERT(__shared_end - __shared_start == 0x17000, "shared map size")
    ASSERT(__shared_end + 0x4000 == __stack_guard, "shared map placement")
    /DISCARD/ : { *(.comment*) *(.eh_frame*) *(.note*) }
}
