ENTRY(_image_header)
SECTIONS {
    /* PC-relative image, offsets only. All permission changes are page boundaries. */
    . = 0;
    __image_start = .;
    .text.boot : ALIGN(4096) { KEEP(*(.text.boot.header)) KEEP(*(.text.boot)) }
    .text : ALIGN(4096) { *(.text .text.*) }
    . = ALIGN(4096);
    __user_start = .;
    .user_text : { KEEP(*(.user_text .user_text.*)) }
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
        . = __shared_start + 0x17000;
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
        __user_guard = .;
        . += 0x1000;
        __user_bottom = .;
        . += 0x10000;
        __user_top = .;
    }
    .user_canvas (NOLOAD) : ALIGN(4096) {
        __user_canvas = .;
        . += 0x100000;
    }
    __image_end = .;
    __image_size = __image_end - __image_start;
    ASSERT(__image_size <= 0x200000, "V7 exceeds image window")
    ASSERT(__rw_start > __ro_start && __ro_start > __user_start, "missing section")
    ASSERT(__user_guard == __stack_guard + 0x11000, "guard layout")
    ASSERT(__user_top == __user_canvas && __image_end == __user_guard + 0x111000, "user layout")
    ASSERT(__shared_end + 0x4000 == __stack_guard, "table placement")
    /DISCARD/ : { *(.comment*) *(.eh_frame*) *(.note*) }
}
