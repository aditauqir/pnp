/-
Lean check for the coloring upper bound used by the best-first search note.
Compile color_search.lean to an external olean first; see astar_color_bound.md.
-/

import color_search

theorem astar_state_bound
    {n q r chosen : Nat}
    (adjacent : Fin n → Fin n → Prop)
    (candidate : Fin n → Prop)
    (color : Fin n → Fin q)
    (vertices : Fin r → Fin n)
    (inCandidate : ∀ i, candidate (vertices i))
    (extensionClique : ∀ i j, i ≠ j → adjacent (vertices i) (vertices j))
    (properOnCandidates : ∀ x y, candidate x → candidate y →
      adjacent x y → color x ≠ color y) :
    chosen + r ≤ chosen + q := by
  let candidateAdj : Fin n → Fin n → Prop := fun x y =>
    candidate x ∧ candidate y ∧ adjacent x y
  have hClique : ∀ i j, i ≠ j → candidateAdj (vertices i) (vertices j) := by
    intro i j hij
    exact ⟨inCandidate i, inCandidate j, extensionClique i j hij⟩
  have hProper : ∀ x y, candidateAdj x y → color x ≠ color y := by
    intro x y h
    exact properOnCandidates x y h.1 h.2.1 h.2.2
  have hCount := clique_size_le_color_count
    candidateAdj color vertices hClique hProper
  exact Nat.add_le_add_left hCount chosen
