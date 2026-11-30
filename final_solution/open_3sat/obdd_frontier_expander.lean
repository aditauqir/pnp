/-
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

An exact ordered branching program cannot merge prefixes whose suffix
behaviour differs.
-/

namespace OBDDFrontier

theorem distinguishable_prefixes_need_distinct_states
    {Prefix State Suffix : Type} [DecidableEq Prefix]
    (state : Prefix → State)
    (residual : Prefix → Suffix → Bool)
    (merge_preserves_behavior : ∀ a b, state a = state b →
      ∀ z, residual a z = residual b z)
    (separated : ∀ a b, a ≠ b → ∃ z, residual a z ≠ residual b z) :
    Function.Injective state := by
  intro a b sameState
  by_cases samePrefix : a = b
  · exact samePrefix
  · obtain ⟨suffix, different⟩ := separated a b samePrefix
    have sameBehavior := merge_preserves_behavior a b sameState suffix
    exact False.elim (different sameBehavior)

#print axioms distinguishable_prefixes_need_distinct_states

end OBDDFrontier
