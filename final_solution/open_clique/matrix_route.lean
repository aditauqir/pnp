/- Adi (Noor Tauqir)
   Small finite check: a positive trace of A^k is not a k-clique test.
   Copyright (C) 2026 Adi (Noor Tauqir). AGPL-3.0.
-/
import Lean

def sumFour (f : Nat → Nat) : Nat := f 0 + f 1 + f 2 + f 3

def c4Edge (u v : Nat) : Bool :=
  decide (((u + 1) % 4 = v) ∨ ((v + 1) % 4 = u))

def walks : Nat → Nat → Nat → Nat
  | 0, u, v => if u == v then 1 else 0
  | n + 1, u, v => sumFour (fun w => if c4Edge u w then walks n w v else 0)

def closedWalks (steps : Nat) : Nat :=
  sumFour (fun u => walks steps u u)

theorem c4_has_32_closed_walks_of_length_four : closedWalks 4 = 32 := by
  decide

theorem c4_is_not_a_four_clique :
    (c4Edge 0 2 && c4Edge 1 3) = false := by
  decide
