# Copyright (C) 2026 Adi (Noor Tauqir) — SPDX-License-Identifier: AGPL-3.0-only
#
# Four-stage verify driver for the Structural Circuit & Formal Witness lane:
#   1. structural lint (scripts/check_netlist.py)
#   2. exhaustive 16-row equivalence (iverilog + vvp, +target=<hex>)
#   3. synthesis (yosys stat; yosys synth_ice40; stat -> SB_LUT4 count)
#   4. Lean witness check, if witnesses/witness_<hex>.lean exists
#
# Usage:
#   .\verify.ps1                 all witnesses
#   .\verify.ps1 -Name 0x377a    one witness (also accepts 377a)

param([string]$Name = "")

$ErrorActionPreference = "Stop"
$repo = Split-Path -Parent $MyInvocation.MyCommand.Definition
Set-Location -LiteralPath $repo
# iverilog calls its helper binaries through an unquoted shell command, so an
# install path containing spaces breaks it.  Expose the suite at C:\oss-cad-suite
# via a directory junction.  vvp's libvvp-1.dll also needs <suite>\lib on PATH.
$cadRoot = "C:\oss-cad-suite"
if (-not (Test-Path -LiteralPath $cadRoot)) {
  New-Item -ItemType Junction -Path $cadRoot -Target "E:\Coding Sam\Research\oss-cad-suite" | Out-Null
}
$env:Path = "$cadRoot\bin;$cadRoot\lib;C:\mingw64\bin;$env:USERPROFILE\.elan\bin;" + $env:Path

$logDir = Join-Path $repo "witnesses\logs"
New-Item -ItemType Directory -Force -Path $logDir | Out-Null
$tmpDir = "C:\oc_sim"
New-Item -ItemType Directory -Force -Path $tmpDir | Out-Null
$utf8 = New-Object System.Text.UTF8Encoding($false)

$all = @(
  [pscustomobject]@{ Name = "0x377a"; Hex = "377a"; MinTree = 7; MinDag = 6; Method = "exhaustive DAG search + formula Dijkstra (fixture)"; Basis = "10 nondeg binary + free NOT" },
  [pscustomobject]@{ Name = "0x6996"; Hex = "6996"; MinTree = 3; MinDag = 3; Method = "exhaustive enumeration (fixture)"; Basis = "10 nondeg binary + free NOT" },
  [pscustomobject]@{ Name = "0x29d6"; Hex = "29d6"; MinTree = 5; MinDag = 5; Method = "formula oracle + available-set DAG BFS (no <=4 witness)"; Basis = "10 nondeg binary + free NOT" }
)

if ($Name -ne "") {
  $key = if ($Name -match '^0[xX]') { $Name } else { "0x$Name" }
  $targets = @($all | Where-Object { $_.Name -eq $key })
  if ($targets.Count -eq 0) { Write-Host "Unknown witness: $Name"; exit 2 }
} else {
  $targets = $all
}

function Emit([string]$Path, [string]$Line) {
  Write-Host $Line
  [System.IO.File]::AppendAllText($Path, $Line + "`n", $utf8)
}

function Invoke-Stage([string]$Exe, [string[]]$Arguments, [string]$LogPath) {
  $text = (& $Exe @Arguments 2>&1 | Out-String)
  $code = $LASTEXITCODE
  if ($null -eq $code) { $code = -1 }
  [System.IO.File]::WriteAllText($LogPath, $text, $utf8)
  Write-Host $text
  return [pscustomobject]@{ Code = $code; Text = $text }
}

$rows = @()
$failures = @()

foreach ($t in $targets) {
  $name = $t.Name
  $hex = $t.Hex
  $log = Join-Path $logDir "verify_$name.log"
  [System.IO.File]::WriteAllText($log, "", $utf8)
  try {
    Emit $log "=== witness $name (target=0x$hex) ==="

    # Stage 1: structural lint
    Emit $log "--- STAGE 1: LINT ---"
    $r1 = Invoke-Stage "python" @("scripts/check_netlist.py", "rtl/witness_$name.sv") (Join-Path $logDir "${name}_stage1_lint.log")
    if ($r1.Code -ne 0) { throw "stage 1 lint failed (exit $($r1.Code))" }

    # Stage 2: exhaustive equivalence
    Emit $log "--- STAGE 2: EQUIVALENCE ---"
    $exe = Join-Path $tmpDir "sim_$hex.vvp"
    if (Test-Path -LiteralPath $exe) { Remove-Item -LiteralPath $exe -Force }
    $r2c = Invoke-Stage "iverilog" @("-g2012", "-o", $exe, "tb/tb_exhaustive.sv", "rtl/witness_$name.sv", "custom_cells/cells.sv") (Join-Path $logDir "${name}_stage2_compile.log")
    if ($r2c.Code -ne 0) { throw "iverilog compile failed (exit $($r2c.Code))" }
    $r2 = Invoke-Stage "vvp" @($exe, "+target=$hex") (Join-Path $logDir "${name}_stage2_sim.log")
    if ($r2.Code -ne 0 -or $r2.Text -notmatch "PASS" -or $r2.Text -match "(?m)^FAIL") {
      throw "exhaustive equivalence failed (exit $($r2.Code))"
    }

    # Stage 3: synthesis
    Emit $log "--- STAGE 3: SYNTHESIS ---"
    $structCmd = "read_verilog -sv rtl/witness_$name.sv custom_cells/cells.sv; proc; splitnets; stat"
    $synthCmd = "read_verilog -sv rtl/witness_$name.sv custom_cells/cells.sv; synth_ice40; stat"
    $r3a = Invoke-Stage "yosys" @("-p", $structCmd) (Join-Path $logDir "${name}_stage3_yosys_struct.log")
    if ($r3a.Code -ne 0) { throw "yosys (struct) failed (exit $($r3a.Code))" }
    $r3b = Invoke-Stage "yosys" @("-p", $synthCmd) (Join-Path $logDir "${name}_stage3_yosys_lut.log")
    if ($r3b.Code -ne 0) { throw "yosys (synth_ice40) failed (exit $($r3b.Code))" }
    $lut = 0
    # yosys prints SB_LUT4 at several intermediate stages; the last match is
    # the final `stat` block after synth_ice40.
    $ms = [regex]::Matches($r3b.Text, '(?mi)^\s*(\d+)\s+SB_LUT4\b')
    if ($ms.Count -eq 0) { $ms = [regex]::Matches($r3b.Text, '(?mi)SB_LUT4\s+(\d+)') }
    if ($ms.Count -gt 0) { $lut = [int]$ms[$ms.Count - 1].Groups[1].Value }
    Emit $log "ice40_lut4=$lut"

    # Stage 4: Lean (optional, written by the sibling agent)
    Emit $log "--- STAGE 4: LEAN ---"
    $leanWitness = Join-Path $repo "witnesses\witness_$name.lean"
    $leanChecked = "SKIP(no-file)"
    if (Test-Path -LiteralPath $leanWitness) {
      $src = [System.IO.File]::ReadAllText($leanWitness)
      $codeOnly = [regex]::Replace($src, '(?s)/-.*?-/', '')
      $codeOnly = [regex]::Replace($codeOnly, '(?m)--[^\n]*', '')
      if ($codeOnly -match "\b(sorry|axiom|admit)\b") {
        throw "Lean witness contains sorry/axiom/admit outside comments"
      }
      # Protocol: the witness extends the frozen magnification.lean; strip any
      # import line (the base file already provides those definitions) and
      # concatenate the base file ahead of the witness body.
      $body = [regex]::Replace($src, '(?m)^\s*import\s+[^\n]*\n?', '')
      $base = [System.IO.File]::ReadAllText((Join-Path $repo "final_solution\magnification\magnification.lean"))
      $combined = $base + "`n`n" + $body
      $combPath = Join-Path $tmpDir "witness_${name}_combined.lean"
      [System.IO.File]::WriteAllText($combPath, $combined, $utf8)
      $r4 = Invoke-Stage "lean" @($combPath) (Join-Path $logDir "${name}_stage4_lean.log")
      if ($r4.Code -ne 0) { throw "lean check failed (exit $($r4.Code))" }
      $leanChecked = "YES"
    } else {
      Emit $log "STAGE 4 LEAN: SKIP (no witnesses/witness_$name.lean yet)"
    }

    $rows += [pscustomobject]@{ T = $name; LUT = $lut; Lean = $leanChecked; Src = $t }
    Emit $log "=== witness ${name}: PASS ==="
  } catch {
    $failures += "$name : $_"
    Emit $log "ERROR: $_"
  }
}

$summaryLog = Join-Path $logDir "summary.log"
[System.IO.File]::WriteAllText($summaryLog, "", $utf8)
Emit $summaryLog "target_hex | n | basis | min_tree | min_dag | ice40_lut4 | lean_checked | lower_bound_method"
foreach ($row in $rows) {
  Emit $summaryLog ("{0} | 4 | {1} | {2} | {3} | {4} | {5} | {6}" -f `
    $row.T, $row.Src.Basis, $row.Src.MinTree, $row.Src.MinDag, $row.LUT, $row.Lean, $row.Src.Method)
}
Write-Host ""
Write-Host "SUMMARY (also in $summaryLog)"
[System.IO.File]::ReadAllText($summaryLog)

if ($failures.Count -gt 0) {
  Write-Host "VERIFY FAILED:"
  foreach ($f in $failures) { Write-Host "  $f" }
  exit 1
}
Write-Host "VERIFY PASS"
