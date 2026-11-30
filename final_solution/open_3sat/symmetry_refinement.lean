import Std

/-!
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

An isomorphism-preserving refinement of signed incidence colors. This checks a
coarser neighbor-sum invariant than the sorted signatures used by the Rust
prepass. It does not verify that Rust source.
-/
namespace IncidenceRefinement

def neighborWeight {n : Nat} (colors : Fin n → Nat) (edge : Bool × Fin n) : Nat :=
  if edge.1 then 2 * colors edge.2 + 1 else 2 * colors edge.2 + 2

def refineColors {n : Nat} (base : Fin n → Nat)
    (adjacent : Fin n → List (Bool × Fin n)) : Nat → Fin n → Nat
  | 0, node => base node
  | rounds + 1, node =>
      refineColors base adjacent rounds node +
        ((adjacent node).map (neighborWeight (refineColors base adjacent rounds))).sum

theorem list_sum_perm {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons value _ ih => simp [ih]
  | swap left right rest =>
      simp only [List.sum_cons]
      omega
  | trans _ _ ihLeft ihRight => exact ihLeft.trans ihRight

theorem refinement_preserves_incidence_isomorphism {n : Nat}
    (base : Fin n → Nat) (adjacent : Fin n → List (Bool × Fin n))
    (perm : Fin n → Fin n)
    (base_preserved : ∀ node, base (perm node) = base node)
    (adjacency_preserved : ∀ node,
      (adjacent (perm node)).Perm ((adjacent node).map (fun edge => (edge.1, perm edge.2)))) :
    ∀ rounds node, refineColors base adjacent rounds (perm node) =
      refineColors base adjacent rounds node := by
  intro rounds
  induction rounds with
  | zero =>
      intro node
      simp [refineColors, base_preserved node]
  | succ rounds ih =>
      intro node
      simp only [refineColors]
      rw [ih node]
      congr 1
      have mapped := List.Perm.map
        (neighborWeight (refineColors base adjacent rounds))
        (adjacency_preserved node)
      have sums := list_sum_perm mapped
      calc
        ((adjacent (perm node)).map (neighborWeight (refineColors base adjacent rounds))).sum =
            (((adjacent node).map (fun edge => (edge.1, perm edge.2))).map
              (neighborWeight (refineColors base adjacent rounds))).sum := sums
        _ = ((adjacent node).map (neighborWeight (refineColors base adjacent rounds))).sum := by
            have hfun : (fun edge => neighborWeight (refineColors base adjacent rounds)
                (edge.1, perm edge.2)) = neighborWeight (refineColors base adjacent rounds) := by
              funext edge
              rcases edge with ⟨sign, neighbor⟩
              simp [neighborWeight, ih neighbor]
            simp [List.map_map, Function.comp_def, hfun]

end IncidenceRefinement

#print axioms IncidenceRefinement.refinement_preserves_incidence_isomorphism
