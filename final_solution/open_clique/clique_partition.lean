import Lean

def CliqueWitness {V : Type} {k : Nat}
    (adj : V → V → Prop) (choose : Fin k → V) : Prop :=
  ∀ i j, i ≠ j → choose i ≠ choose j ∧ adj (choose i) (choose j)

def PartiteAdj {V : Type} {k : Nat}
    (adj : V → V → Prop) (x y : Fin k × V) : Prop :=
  x.1 ≠ y.1 ∧ x.2 ≠ y.2 ∧ adj x.2 y.2

theorem clique_witness_iff_partite_transversal
    {V : Type} {k : Nat} (adj : V → V → Prop)
    (choose : Fin k → V) :
    CliqueWitness adj choose ↔
      CliqueWitness (PartiteAdj adj) (fun i => (i, choose i)) := by
  constructor
  · intro h i j hij
    obtain ⟨hne, hedge⟩ := h i j hij
    constructor
    · intro hpair
      exact hij (congrArg Prod.fst hpair)
    · exact ⟨hij, hne, hedge⟩
  · intro h i j hij
    obtain ⟨_, hparts⟩ := h i j hij
    obtain ⟨_, hne, hedge⟩ := hparts
    exact ⟨hne, hedge⟩
