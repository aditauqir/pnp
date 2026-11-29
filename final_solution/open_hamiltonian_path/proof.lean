/-
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

This file proves facts about a Hamiltonian-path certificate. It does not prove
that the Rust subset search is polynomial, or that P = NP.
-/
import Std

namespace HamiltonianPath

def edgesAlong (edge : Nat → Nat → Bool) : List Nat → Bool
  | [] => true
  | [_] => true
  | left :: right :: rest => edge left right && edgesAlong edge (right :: rest)

def verify (edge : Nat → Nat → Bool) (vertexCount : Nat) (path : List Nat) : Bool :=
  (path.length == vertexCount) &&
    decide path.Nodup &&
    path.all (fun vertex => decide (vertex < vertexCount)) &&
    edgesAlong edge path

def Certificate (edge : Nat → Nat → Bool) (vertexCount : Nat) (path : List Nat) : Prop :=
  path.length = vertexCount ∧
    path.Nodup ∧
    (∀ vertex, vertex ∈ path → vertex < vertexCount) ∧
    edgesAlong edge path = true

theorem all_below_iff (vertexCount : Nat) (path : List Nat) :
    path.all (fun vertex => decide (vertex < vertexCount)) = true ↔
      ∀ vertex, vertex ∈ path → vertex < vertexCount := by
  induction path with
  | nil => simp
  | cons head tail ih =>
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq, ih,
        List.mem_cons]
      constructor
      · rintro ⟨headBelow, tailBelow⟩ vertex (rfl | member)
        · exact headBelow
        · exact tailBelow vertex member
      · intro allBelow
        exact ⟨allBelow head (Or.inl rfl), fun vertex member =>
          allBelow vertex (Or.inr member)⟩

theorem verify_iff_certificate (edge : Nat → Nat → Bool)
    (vertexCount : Nat) (path : List Nat) :
    verify edge vertexCount path = true ↔ Certificate edge vertexCount path := by
  simp [verify, Certificate, and_assoc]

-- A subset-DP transition adds a new endpoint only when the final edge exists.
-- This is the local recurrence step used by the Rust solver.
theorem endpoint_step (edge : Nat → Nat → Bool) (first second : Nat)
    (rest : List Nat) :
    edgesAlong edge (first :: second :: rest) =
      (edge first second && edgesAlong edge (second :: rest)) := rfl

theorem singleton_is_path (edge : Nat → Nat → Bool) (vertex : Nat) :
    edgesAlong edge [vertex] = true := rfl

end HamiltonianPath
