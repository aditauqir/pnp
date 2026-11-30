/-
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.
-/

import Lean

def UEntry (i : Fin 5) (t : Fin 3) : Int :=
  let x : Int := Int.ofNat i.val
  if t.val = 0 then 1 else if t.val = 1 then x else x * x

def VEntry (j : Fin 5) (t : Fin 3) : Int :=
  match j.val with
  | 0 => if t.val = 0 then 12 else if t.val = 1 then -10 else 2
  | 1 => if t.val = 0 then 24 else if t.val = 1 then -14 else 2
  | 2 => if t.val = 0 then 0 else if t.val = 1 then 12 else -3
  | 3 => if t.val = 0 then 0 else if t.val = 1 then -2 else 2
  | 4 => if t.val = 0 then 4 else if t.val = 1 then -6 else 2
  | _ => 0

def FitC5 (i j : Fin 5) : Int :=
  UEntry i 0 * VEntry j 0 +
  UEntry i 1 * VEntry j 1 +
  UEntry i 2 * VEntry j 2

theorem fit_matrix_diagonal_is_12 :
    ∀ i : Fin 5, FitC5 i i = 12 := by decide

def c5Nonedges : List (Nat × Nat) :=
  [(0, 2), (2, 0), (0, 3), (3, 0), (1, 3), (3, 1),
   (1, 4), (4, 1), (2, 4), (4, 2)]

def IsC5Nonedge (i j : Fin 5) : Prop :=
  (i.val, j.val) ∈ c5Nonedges

theorem fit_matrix_zero_on_c5_nonedges :
    ∀ i j : Fin 5, IsC5Nonedge i j → FitC5 i j = 0 := by
  unfold IsC5Nonedge
  decide

theorem fit_matrix_minor_012_is_144 :
    FitC5 0 0 * (FitC5 1 1 * FitC5 2 2 - FitC5 1 2 * FitC5 2 1) -
    FitC5 0 1 * (FitC5 1 0 * FitC5 2 2 - FitC5 1 2 * FitC5 2 0) +
    FitC5 0 2 * (FitC5 1 0 * FitC5 2 1 - FitC5 1 1 * FitC5 2 0) = 144 := by decide
