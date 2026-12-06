/-!
Copyright (C) 2026 Adi (Noor Tauqir)
SPDX-License-Identifier: AGPL-3.0-only

# Lean-certified circuit witness for the 4-input table `0x6996` (parity4)

This block is checked by CONCATENATION with
`final_solution/magnification/magnification.lean` (it does NOT re-import
`Std`; it reuses `Gate`, `List.wfCircuit`, `evalCircuit`, `decodeRow`, and
`MCSP` from that file).

## What is proved

`MCSP 4 19 T` where `T` is the 16-entry truth table of `0x6996`, whose bit
`r` is the output on the assignment `decodeRow 4 r` (little endian).  This is
parity on 4 bits: `T[r] = (popcount r) mod 2`.

## The circuit

The RTL description (probe_results.md, Probe 3, "Parity check") is the XOR
tree `(x0 XOR x1) XOR (x2 XOR x3)`: three XOR gates, depth 2.

The Lean gate language is `{const, var, and2, or2, not1}` with no XOR, so
each XOR expands to three gates:

    XOR(a,b) = or2 (and2 a (not1 b)) (and2 (not1 a) b)

The two subtree outputs `p = x0 XOR x1` and `q = x2 XOR x3` are then combined
by the same expansion.  Positions (zero-based):

    0  var 0         x0
    1  var 1         x1
    2  var 2         x2
    3  var 3         x3
    4  not1 0        ~x0
    5  not1 1        ~x1
    6  not1 2        ~x2
    7  not1 3        ~x3
    8  and2 0 5      x0 & ~x1
    9  and2 4 1      ~x0 & x1
    10 or2 8 9       p = x0 XOR x1
    11 and2 2 7      x2 & ~x3
    12 and2 6 3      ~x2 & x3
    13 or2 11 12     q = x2 XOR x3
    14 not1 10       ~p
    15 not1 13       ~q
    16 and2 10 15    p & ~q
    17 and2 14 13    ~p & q
    18 or2 16 17     output = p XOR q = parity4

The last gate (position 18) is the circuit output, so the netlist has
length 19.  (The bare XOR-gate count is 3; the expansion cost is the two
input-variable negations, the four subtree negations `~x0..~x3`, the two
subtree-output negations `~p,~q`, and 9 AND/OR gates.)

## Epistemic status

This is an exact fixed-`n` UPPER bound: it exhibits one 19-entry gate list
computing `0x6996`.  It is not an asymptotic lower bound and not a `P != NP`
claim.  The RTL basis (with a real XOR gate) computes parity4 with 3 gates at
depth 2, which the probe records separately.
-/

namespace Witness0x6996

/-- The 16-bit truth table of `0x6996`, little endian (parity4). -/
def T : Array Bool :=
  #[false, true, true, false, true, false, false, true,
    true, false, false, true, false, true, true, false]

/-- The expanded 19-entry XOR-tree netlist described in the header. -/
def gs : List Gate :=
  [ .var 0, .var 1, .var 2, .var 3,
    .not1 0, .not1 1, .not1 2, .not1 3,
    .and2 0 5, .and2 4 1, .or2 8 9,
    .and2 2 7, .and2 6 3, .or2 11 12,
    .not1 10, .not1 13,
    .and2 10 15, .and2 14 13,
    .or2 16 17 ]

theorem T_size : T.size = 2 ^ 4 := by decide

theorem gs_length : gs.length = 19 := by decide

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

/-- **The witness theorem**: parity4 has a 19-entry circuit over `n = 4`. -/
theorem mcsp_0x6996 : MCSP 4 19 T :=
  ⟨T_size, gs, by decide, gs_wf, rows'⟩

end Witness0x6996

#print axioms Witness0x6996.mcsp_0x6996
