/-!
Copyright (C) 2026 Adi (Noor Tauqir)
SPDX-License-Identifier: AGPL-3.0-only

# Lean-certified circuit witness for the 4-input table `0x29d6`

This block is checked by CONCATENATION with
`final_solution/magnification/magnification.lean` (it does NOT re-import
`Std`; it reuses `Gate`, `List.wfCircuit`, `evalCircuit`, `decodeRow`, and
`MCSP` from that file).

## What is proved

`MCSP 4 21 T` where `T` is the 16-entry truth table of `0x29d6`, whose bit
`r` is the output on the assignment `decodeRow 4 r` (little endian: variable
`i` reads bit `i` of `r`).

## The circuit

The minimum-DAG search (`search/d0x29d6/dag0x29d6.rs`) gives DAG size 5 and
formula (tree) size 5 (both minimum; the target is absent from every
available-set of depth ≤ 4).  With NOT free, the five binary gates are

    g1 = XOR(x3, x2)     -> 0x0ff0
    g2 = NAND(x2, x1)    -> 0x3f3f
    g3 = XOR(g1, ~x1)    -> 0x3cc3
    g4 = AND(g2, ~x0)    -> 0x1515
    g5 = XOR(g4, g3)     -> 0x29d6   (= target)

The Lean gate language is `{const, var, and2, or2, not1}` with no XOR/NAND,
so each XOR expands as `XOR(a,b) = (a|b) & ~(a&b)` and NAND as `~(a&b)`.
Negations are shared (`~x0`, `~x1` appear once).  Positions (zero-based, the
index a later gate reads):

     0  var 0         x0
     1  var 1         x1
     2  var 2         x2
     3  var 3         x3
     4  not1 0        ~x0
     5  not1 1        ~x1
     6  and2 2 1      x2 & x1
     7  not1 6        g2 = NAND(x2,x1)
     8  and2 7 4      g4 = AND(g2, ~x0)
     9  or2 3 2       x3 | x2
     10 and2 3 2      x3 & x2
     11 not1 10       ~(x3 & x2)
     12 and2 9 11     g1 = XOR(x3,x2)
     13 or2 12 5      g1 | ~x1
     14 and2 12 5     g1 & ~x1
     15 not1 14       ~(g1 & ~x1)
     16 and2 13 15    g3 = XOR(g1, ~x1)
     17 or2 8 16      g4 | g3
     18 and2 8 16     g4 & g3
     19 not1 18       ~(g4 & g3)
     20 and2 17 19    g5 = output

The last gate (position 20) is the circuit output, so this is the claimed
netlist of length 21.

## Epistemic status

This is an exact fixed-`n` UPPER bound: it exhibits one 21-entry gate list
computing `0x29d6`.  It is not an asymptotic lower bound and not a `P != NP`
claim.  `search/d0x29d6/dag0x29d6.rs` separately certifies that `0x29d6`
needs exactly 5 RTL binary gates (DAG) at fixed `n = 4`, a lower bound in a
*different* gate basis (the ten binary Boolean functions with NOT free), not
in this Lean basis.
-/

namespace Witness0x29d6

/-- The 16-bit truth table of `0x29d6`, little endian: entry `r` is the
output on assignment `r`, i.e. bit `r` of the hex value. -/
def T : Array Bool :=
  #[false, true, true, false, true, false, true, true,
    true, false, false, true, false, true, false, false]

/-- The expanded 21-entry netlist described in the header. -/
def gs : List Gate :=
  [ .var 0, .var 1, .var 2, .var 3,
    .not1 0, .not1 1,
    .and2 2 1, .not1 6, .and2 7 4,
    .or2 3 2, .and2 3 2, .not1 10, .and2 9 11,
    .or2 12 5, .and2 12 5, .not1 14, .and2 13 15,
    .or2 8 16, .and2 8 16, .not1 18, .and2 17 19 ]

theorem T_size : T.size = 2 ^ 4 := by decide

theorem gs_length : gs.length = 21 := by decide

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

/-- **The witness theorem**: `0x29d6` has a 21-entry circuit over `n = 4`. -/
theorem mcsp_0x29d6 : MCSP 4 21 T :=
  ⟨T_size, gs, by decide, gs_wf, rows'⟩

end Witness0x29d6

#print axioms Witness0x29d6.mcsp_0x29d6
