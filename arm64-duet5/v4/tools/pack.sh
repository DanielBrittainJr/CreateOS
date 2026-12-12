#!/usr/bin/env bash
# Build local files only. No device paths or partitions are accepted as inputs.
set -euo pipefail
cd "$(dirname "$0")/.."
(cd upstream && sha256sum --quiet --check sources.sha256)
board=upstream/arch/arm64/boot/dts/qcom/sc7180-trogdor-homestar-r4.dts
cpp -nostdinc -Iupstream/include -undef -D__DTS__ -x assembler-with-cpp "$board" |
  dtc -q -I dts -O dtb -o out/homestar-r4.dtb -
cd out
dt=homestar-r4.dtb
[ "$(fdtget -t s "$dt" / model)" = "Google Homestar (rev4+)" ]
[ "$(fdtget -t s "$dt" /soc@0/geniqup@8c0000/i2c@888000/bridge@8/aux-bus/panel compatible)" = "samsung,atna33xc20" ]
# A separate synthetic test fixture. Never included in the boot image.
model=fixture.dtb
cp "$dt" "$model"
fdtput -c "$model" /firmware/coreboot /reserved-memory/ramoops
fdtput -t x "$model" /firmware/coreboot board-id 5
fdtput -t x "$model" /firmware/coreboot sku-id 0
fdtput -t x "$model" /firmware/coreboot reg 0 ffec5000 0 3b0 0 ffec5000 0 13b000
fdtput -t x "$model" /reserved-memory/ramoops reg 0 ffec7000 0 100000
fdtput -t x "$model" /reserved-memory/ramoops console-size 40000
fdtput -t x "$model" /reserved-memory/ramoops pmsg-size 20000
fdtput -t x "$model" /reserved-memory/ramoops ftrace-size 20000
export SOURCE_DATE_EPOCH=1797033600
lz4 -q -f Image Image.lz4
printf '%s\n' createos_duet5_display_v4 > cmdline.txt
head -c 512 /dev/zero > bootloader.bin
mkimage -D '-I dts -O dtb -p 2048' -f auto -A arm64 -O linux -T kernel -C lz4 -a 0 -d Image.lz4 -b homestar-r4.dtb duet5-v4.itb
keys=/usr/share/vboot/devkeys
k=createos-duet5-v4.kpart
futility vbutil_kernel --pack "$k" --keyblock "$keys/kernel.keyblock" --signprivate "$keys/kernel_data_key.vbprivk" --version 1 --config cmdline.txt --bootloader bootloader.bin --vmlinuz duet5-v4.itb --arch arm
futility vbutil_kernel --verify "$k" --signpubkey "$keys/kernel_subkey.vbpubk"
sha256sum Image Image.lz4 "$dt" duet5-v4.itb "$k" > SHA256SUMS
cat SHA256SUMS
