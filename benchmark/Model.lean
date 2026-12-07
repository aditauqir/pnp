/-
Copyright (C) 2026 Adi (Noor Tauqir)
SPDX-License-Identifier: AGPL-3.0-only

Shared minimal model for the compiled-hallucinations benchmark.  It is a
reduced encoding of the machine/table notions used by paper1/paper2, not a
replacement for them: each benchmark module imports this file and states one
concrete, compiled claim about it.
-/
import Std

namespace Bench

/-- A Boolean tape as a function of the cell index. -/
def Tape := Nat → Bool

/-- A finite-control machine with an absorbing halt control. -/
structure Mach where
  states : Nat
  pos : 0 < states
  halt : Nat
  hlt : halt < states
  step : Nat → Bool → Nat
  absorb : ∀ b, step halt b = halt

/-- The control after `k` steps on tape `T`. -/
def runK (M : Mach) : Nat → Tape → Nat
  | 0, _ => 0
  | k + 1, T => M.step (runK M k T) (T k)

/-- Number of one bits in the first `k` cells. -/
def ones (T : Tape) (k : Nat) : Nat :=
  (List.range k).foldl (fun acc i => if T i then acc + 1 else acc) 0

/-- A size bound parameterized by a declared state count (C4 padding). -/
def paddedBound (states : Nat) : Nat := 2 * (2 * states + 2) ^ 7

/-- A size bound parameterized by a reachable control count (the repair). -/
def tightBound (Q : Nat) : Nat := 2 * (2 * Q + 2) ^ 7

end Bench
