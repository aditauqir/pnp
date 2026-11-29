/-!
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

Lean checks that its merge sort returns a sorted permutation of the input.
This theorem does not prove the runtime bound or verify the separate Rust code.
-/

def natLeBool (left right : Nat) : Bool := decide (left ≤ right)

def mergeSortNat (values : List Nat) : List Nat :=
  List.mergeSort values natLeBool

/- Transitivity lets the library prove the output order. -/
theorem mergeSortNat_sorted (values : List Nat) :
    List.Pairwise (fun left right => natLeBool left right = true)
      (mergeSortNat values) := by
  unfold mergeSortNat
  apply List.pairwise_mergeSort
  · intro left middle right leftLeMiddle middleLeRight
    apply decide_eq_true
    exact Nat.le_trans
      (of_decide_eq_true leftLeMiddle)
      (of_decide_eq_true middleLeRight)
  · intro left right
    rcases Nat.le_total left right with leftLeRight | rightLeLeft
    · simp [natLeBool, leftLeRight]
    · simp [natLeBool, rightLeLeft]

/- The library also proves no item is lost or added. -/
theorem mergeSortNat_permutation (values : List Nat) :
    List.Perm (mergeSortNat values) values := by
  unfold mergeSortNat
  exact List.mergeSort_perm values natLeBool

theorem mergeSortNat_correct (values : List Nat) :
    List.Pairwise (fun left right => natLeBool left right = true)
        (mergeSortNat values) ∧
    List.Perm (mergeSortNat values) values := by
  exact ⟨mergeSortNat_sorted values, mergeSortNat_permutation values⟩
