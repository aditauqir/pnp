import Lean

def edgesA : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 4), (0, 5), (1, 2), (1, 3), (1, 5), (2, 3), (2, 4)]

def edgesB : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (0, 6), (1, 2), (1, 3), (1, 5), (2, 3), (2, 4)]

def adjFrom {n : Nat} (edges : List (Nat × Nat))
    (i j : Fin n) : Bool :=
  decide ((i.val, j.val) ∈ edges) || decide ((j.val, i.val) ∈ edges)

def AdjA : Fin 7 → Fin 7 → Bool := adjFrom edgesA
def AdjB : Fin 7 → Fin 7 → Bool := adjFrom edgesB

def HasTriangle {n : Nat} (adj : Fin n → Fin n → Bool) : Prop :=
  ∃ a b c : Fin n,
    a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    adj a b = true ∧ adj a c = true ∧ adj b c = true

def HasFourClique {n : Nat} (adj : Fin n → Fin n → Bool) : Prop :=
  ∃ a b c d : Fin n,
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    adj a b = true ∧ adj a c = true ∧ adj a d = true ∧
    adj b c = true ∧ adj b d = true ∧ adj c d = true

theorem graphA_has_triangle : HasTriangle (n := 7) AdjA := by
  unfold HasTriangle
  decide

theorem graphA_has_no_four_clique : ¬ HasFourClique (n := 7) AdjA := by
  unfold HasFourClique
  decide

theorem graphB_has_four_clique : HasFourClique (n := 7) AdjB := by
  unfold HasFourClique
  decide

theorem hoffman_rounding_gap_arithmetic :
    11 * 11 < 125 ∧ 125 < 12 * 12 := by omega

def bitNat (b : Bool) : Nat := if b then 1 else 0

def PrincipalMinorOne {k : Nat} (adj : Fin k → Fin k → Bool)
    (i j : Fin k) : Prop :=
  1 = bitNat (adj i j) * bitNat (adj j i)

theorem principal_two_by_two_minors_iff_clique_matrix
    {k : Nat} (adj : Fin k → Fin k → Bool) :
    (∀ i j, i ≠ j → PrincipalMinorOne adj i j) ↔
      (∀ i j, i ≠ j → adj i j = true) := by
  constructor
  · intro h i j hij
    have hminor := h i j hij
    cases h1 : adj i j <;> cases h2 : adj j i <;>
      simp [PrincipalMinorOne, bitNat, h1, h2] at hminor ⊢
  · intro h i j hij
    have hij' := h i j hij
    have hji' := h j i (Ne.symm hij)
    simp [PrincipalMinorOne, bitNat, hij', hji']
