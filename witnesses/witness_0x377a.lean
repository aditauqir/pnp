/-!
Copyright (C) 2026 Adi (Noor Tauqir)
SPDX-License-Identifier: AGPL-3.0-only

# Lean-certified circuit witness for the 4-input table `0x377a`

This block is checked by CONCATENATION with
`final_solution/magnification/magnification.lean` (it does NOT re-import
`Std`; it reuses `Gate`, `List.wfCircuit`, `evalCircuit`, `decodeRow`, and
`MCSP` from that file).

## What is proved

`MCSP 4 18 T` where `T` is the 16-entry truth table of `0x377a`, whose bit
`r` is the output on the assignment `decodeRow 4 r` (little endian: variable
`i` reads bit `i` of `r`).

## The circuit

The RTL description (probe_results.md, Probe 3, Part C; DAG size 6) is

    g1 = NOR(x2, x3)          -> 0x000f
    g2 = AND(~g1, ~x1)        -> 0x3330
    g3 = XOR(g1, ~x0)         -> 0x555a
    g4 = OR(~x3, ~x2)         -> 0x0fff
    g5 = AND(g4, g3)          -> 0x055a
    g6 = OR(g5, g2)           -> 0x377a   (= target)

The Lean gate language is `{const, var, and2, or2, not1}` with no XOR/NOR, so
the netlist below expands them:

    NOR(a,b)   = not1 (or2 a b)
    XOR(a,b)   = or2 (and2 a (not1 b)) (and2 (not1 a) b)

Because `g3 = XOR(g1, ~x0)` we use `not1 (~x0) = x0` directly, which keeps the
expanded list at 18 entries.  Positions (zero-based, the index a later gate
reads):

    0  var 0         x0
    1  var 1         x1
    2  var 2         x2
    3  var 3         x3
    4  not1 0        ~x0
    5  not1 1        ~x1
    6  not1 2        ~x2
    7  not1 3        ~x3
    8  or2 2 3       x2 | x3
    9  not1 8        g1 = NOR(x2,x3)
    10 not1 9        ~g1
    11 and2 10 5     g2 = AND(~g1,~x1)
    12 and2 9 0      AND(g1,x0)        -- = AND(g1, ~~x0)
    13 and2 10 4     AND(~g1,~x0)
    14 or2 12 13     g3 = XOR(g1,~x0)
    15 or2 7 6       g4 = OR(~x3,~x2)
    16 and2 15 14    g5
    17 or2 16 11     g6 = output

The last gate (position 17) is the circuit output, so this is the claimed
netlist of length 18.

## Epistemic status

This is an exact fixed-`n` UPPER bound: it exhibits one 18-entry gate list
computing `0x377a`.  It is not an asymptotic lower bound and not a `P != NP`
claim; `probe_results.md` separately certifies that `0x377a` needs exactly 6
RTL gates (DAG) / 7 formula gates, which is a lower bound in a *different*
gate basis (ten binary Boolean functions), not in this Lean basis.
-/

namespace Witness0x377a

/-- The 16-bit truth table of `0x377a`, little endian: entry `r` is the
output on assignment `r`, i.e. bit `r` of the hex value. -/
def T : Array Bool :=
  #[false, true, false, true, true, true, true, false,
    true, true, true, false, true, true, false, false]

/-- The expanded 18-entry netlist described in the header. -/
def gs : List Gate :=
  [ .var 0, .var 1, .var 2, .var 3,
    .not1 0, .not1 1, .not1 2, .not1 3,
    .or2 2 3,
    .not1 8,
    .not1 9,
    .and2 10 5,
    .and2 9 0,
    .and2 10 4,
    .or2 12 13,
    .or2 7 6,
    .and2 15 14,
    .or2 16 11 ]

theorem T_size : T.size = 2 ^ 4 := by decide

theorem gs_length : gs.length = 18 := by decide

/-- The netlist is well formed: every reference points strictly backwards. -/
theorem gs_wf : gs.wfCircuit = true := by decide

/-- All sixteen row equalities, packaged over `Fin 16` so that `decide` can
close them in one kernel computation. -/
theorem rows :
    ∀ r : Fin 16, evalCircuit 4 gs (decodeRow 4 r.val) = T[r.val]! := by
  decide

/-- The row condition in the exact shape `MCSP` expects. -/
theorem rows' :
    ∀ r < 2 ^ 4, evalCircuit 4 gs (decodeRow 4 r) = T[r]! := by
  intro r hr
  exact rows ⟨r, by simpa using hr⟩

/-- **The witness theorem**: `0x377a` has an 18-entry circuit over `n = 4`. -/
theorem mcsp_0x377a : MCSP 4 18 T :=
  ⟨T_size, gs, by decide, gs_wf, rows'⟩

end Witness0x377a

#print axioms Witness0x377a.mcsp_0x377a
