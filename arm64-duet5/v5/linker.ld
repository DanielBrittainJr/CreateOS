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
    }
    __image_end = .;
    __image_size = __image_end - __image_start;
    ASSERT(__image_size <= 0x200000, "V5 exceeds reserved image window")
    ASSERT(__rw_start > __ro_start && __ro_start > 0, "missing section")
    ASSERT((__stack_guard & 4095) == 0, "guard alignment")
    /DISCARD/ : { *(.comment*) *(.eh_frame*) *(.note*) }
}
