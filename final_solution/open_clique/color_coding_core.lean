import Lean

def IsClique {V : Type} (adj : V → V → Prop) (s : V → Prop) : Prop :=
  ∀ x y, s x → s y → x ≠ y → adj x y

def IsIndependent {V : Type} (adj : V → V → Prop) (s : V → Prop) : Prop :=
  ∀ x y, s x → s y → ¬ adj x y

def complementAdj {V : Type} (adj : V → V → Prop) : V → V → Prop :=
  fun x y => x ≠ y ∧ ¬ adj x y

def IsVertexCover {V : Type} (adj : V → V → Prop) (cover : V → Prop) : Prop :=
  ∀ x y, adj x y → cover x ∨ cover y

theorem clique_iff_independent_complement {V : Type}
    (adj : V → V → Prop) (s : V → Prop) :
    IsClique adj s ↔ IsIndependent (complementAdj adj) s := by
  constructor
  · intro h x y hx hy hcomp
    exact hcomp.2 (h x y hx hy hcomp.1)
  · intro h x y hx hy hxy
    classical
    by_cases hadj : adj x y
    · exact hadj
    · exact False.elim (h x y hx hy ⟨hxy, hadj⟩)

theorem independent_iff_complement_vertex_cover {V : Type}
    (adj : V → V → Prop) (s : V → Prop) :
    IsIndependent adj s ↔ IsVertexCover adj (fun x => ¬ s x) := by
  constructor
  · intro h x y hedge
    by_cases hx : s x
    · by_cases hy : s y
      · exact False.elim (h x y hx hy hedge)
      · exact Or.inr hy
    · exact Or.inl hx
  · intro h x y hx hy hedge
    rcases h x y hedge with hnx | hny
    · exact hnx hx
    · exact hny hy

theorem clique_iff_complement_vertex_cover {V : Type}
    (adj : V → V → Prop) (s : V → Prop) :
    IsClique adj s ↔
      IsVertexCover (complementAdj adj) (fun x => ¬ s x) := by
  calc
    IsClique adj s ↔ IsIndependent (complementAdj adj) s :=
      clique_iff_independent_complement adj s
    _ ↔ IsVertexCover (complementAdj adj) (fun x => ¬ s x) :=
      independent_iff_complement_vertex_cover (complementAdj adj) s

theorem rainbow_vertices_are_distinct {V C : Type} {k : Nat}
    (vertices : Fin k → V) (color : V → C)
    (rainbow : ∀ i j, i ≠ j → color (vertices i) ≠ color (vertices j)) :
    Function.Injective vertices := by
  intro i j hsame
  by_cases hEq : i = j
  · exact hEq
  · exact False.elim (rainbow i j hEq (congrArg color hsame))

def threeVertexStar (x y : Fin 3) : Prop :=
  (x.val = 0 ∧ y.val = 1) ∨ (x.val = 1 ∧ y.val = 0) ∨
  (x.val = 0 ∧ y.val = 2) ∨ (x.val = 2 ∧ y.val = 0)

theorem colorful_path_need_not_be_clique :
    threeVertexStar (1 : Fin 3) 0 ∧
    threeVertexStar 0 2 ∧
    (1 : Fin 3) ≠ 0 ∧ 0 ≠ 2 ∧ 1 ≠ 2 ∧
    ¬ threeVertexStar (1 : Fin 3) 2 := by
  simp [threeVertexStar]
