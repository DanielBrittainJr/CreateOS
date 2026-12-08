# CreateOS v2 — Zero-Python Bootstrapper for the Pure-Rust + Verus Build Engine
# Usage:
#   pwsh -File tools/build.ps1 self-test
#   pwsh -File tools/build.ps1 prove
#   pwsh -File tools/build.ps1 build [--no-qemu]
#   pwsh -File tools/build.ps1 check-lock

param(
    [Parameter(ValueFromRemainingArguments = $true)]
    [string[]]$BuildArgs
)

$ErrorActionPreference = "Stop"
$Root = Split-Path -Parent $PSScriptRoot
$LockPath = Join-Path $Root "tools\tools.lock.json"
$Lock = Get-Content -Raw $LockPath | ConvertFrom-Json

$env:RUSTUP_TOOLCHAIN = $Lock.toolchain.name
$Rustc = $Lock.toolchain.binaries."rustc.exe".path
$VerusHost = Join-Path $Lock.verus_host.dir "verus.exe"
$VerusHostDir = $Lock.verus_host.dir

$VerOut = Join-Path $Root "out\build-verified"
$EngOut = Join-Path $Root "out\build-engine"
$Exe = Join-Path $EngOut "createos-build.exe"

New-Item -ItemType Directory -Force -Path $VerOut | Out-Null
New-Item -ItemType Directory -Force -Path $EngOut | Out-Null

# Check if createos-build.exe needs (re)bootstrapping
$NeedsBootstrap = -not (Test-Path $Exe)
if (-not $NeedsBootstrap) {
    $ExeTime = (Get-Item $Exe).LastWriteTimeUtc
    $SrcFiles = Get-ChildItem -Path (Join-Path $Root "build") -Recurse -Filter "*.rs"
    foreach ($f in $SrcFiles) {
        if ($f.LastWriteTimeUtc -gt $ExeTime) {
            $NeedsBootstrap = $true
            break
        }
    }
}

if ($NeedsBootstrap) {
    Write-Host "=== Bootstrapping Pure-Rust + Verus Build Engine (zero Python) ==="
    foreach ($crate in @("release_gate", "cost_gate", "ecs_graph")) {
        $src = Join-Path $Root "build\verified\$crate.rs"
        $vir = Join-Path $VerOut "$crate.vir"
        $rlib = Join-Path $VerOut "lib$crate.rlib"
        & $VerusHost $src `
            --crate-name $crate --crate-type lib --triggers-mode silent `
            --export $vir `
            --compile -C overflow-checks=on -C opt-level=2 `
            -o $rlib
        if ($LASTEXITCODE -ne 0) {
            throw "Bootstrap Verus verification failed for build/verified/$crate.rs"
        }
    }

    & $Rustc `
        --edition 2021 -C overflow-checks=on -C opt-level=2 -D warnings `
        --extern "ecs_graph=$(Join-Path $VerOut 'libecs_graph.rlib')" `
        --extern "release_gate=$(Join-Path $VerOut 'librelease_gate.rlib')" `
        --extern "cost_gate=$(Join-Path $VerOut 'libcost_gate.rlib')" `
        -L "dependency=$VerusHostDir" `
        (Join-Path $Root "build\src\main.rs") `
        -o $Exe
    if ($LASTEXITCODE -ne 0) {
        throw "Bootstrap rustc compilation failed for build/src/main.rs"
    }
}

if (-not $BuildArgs -or $BuildArgs.Count -eq 0) {
    $BuildArgs = @("build")
}

& $Exe @BuildArgs
exit $LASTEXITCODE
