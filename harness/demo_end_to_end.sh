#!/usr/bin/env bash
# Copyright (C) 2026 Adi (Noor Tauqir) -- SPDX-License-Identifier: AGPL-3.0-only
# End-to-end oversight demo: catch the compiled vacuities, pass the repair.
set -euo pipefail
cd "$(dirname "$0")/.."

PY=${PY:-python}
M="final_solution/magnification/magnification.lean"

echo "=== Stage 1: kernel & anti-cheat gate ==="
"$PY" -m harness.actual_align gate "$M"

echo "=== Stage 2: information firewall (alpha-renamed) ==="
mkdir -p probes/bin
"$PY" -m harness.actual_align firewall paper2/M2B.lean --anonymize \
  --out probes/bin/M2B_anon.lean

echo "=== Stage 3: blind red-team attack synthesis ==="
"$PY" -m harness.actual_align attack "$M"

echo "=== Stage 4: dual-modality Rust probes ==="
"$PY" -m harness.actual_align probe

echo "ALL STAGES PASS"
