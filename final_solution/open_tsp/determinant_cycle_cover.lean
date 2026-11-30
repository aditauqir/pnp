import Std

/-!
The ordinary determinant expansion of a directed adjacency matrix sums
cycle-cover terms. This finite instance has determinant +1 but no Hamilton
cycle: its only allowed permutation is two disjoint transpositions.
-/

def range4 : List Nat := [0, 1, 2, 3]

def candidates4 : List (List Nat) :=
  range4.flatMap (fun a =>
    range4.flatMap (fun b =>
      range4.flatMap (fun c =>
        range4.map (fun d => [a, b, c, d]))))

def permutations4 : List (List Nat) := candidates4.filter (fun p => decide p.Nodup)

def splitPairArc (u v : Nat) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 0) ||
  (u == 2 && v == 3) || (u == 3 && v == 2)

def cycleCoverTermNonzero (p : List Nat) : Bool :=
  p.length == 4 &&
    (range4.all (fun i => splitPairArc i (p[i]!)))

def inversionCount4 (p : List Nat) : Nat :=
  (range4.foldl (fun total i =>
    total + (range4.filter (fun j => i < j && p[i]! > p[j]!)).length) 0)

def signedDeterminantTerm (p : List Nat) : Int :=
  if cycleCoverTermNonzero p then
    if inversionCount4 p % 2 == 0 then 1 else -1
  else 0

def determinantExpansionValue : Int :=
  permutations4.foldl (fun total p => total + signedDeterminantTerm p) 0

theorem there_are_24_permutations_of_four : permutations4.length = 24 := by
  decide

theorem only_nonzero_cycle_cover_permutation :
    (permutations4.filter cycleCoverTermNonzero) = [[1, 0, 3, 2]] := by
  decide

theorem the_cycle_cover_term_has_positive_sign :
    inversionCount4 [1, 0, 3, 2] = 2 := by
  decide

theorem determinant_expansion_is_one : determinantExpansionValue = 1 := by
  decide

def rootedTours4 : List (List Nat) :=
  [[0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3],
   [0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2, 1]]

def tourUsesSplitPairArcs (tour : List Nat) : Bool :=
  (range4.all (fun i =>
    splitPairArc tour[i]! tour[(i + 1) % 4]!))

theorem no_hamilton_tour_uses_only_split_pair_arcs :
    (rootedTours4.any tourUsesSplitPairArcs) = false := by
  decide

def squarefreeBasisCount : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * squarefreeBasisCount n

theorem four_variable_squarefree_basis_has_16_terms :
    squarefreeBasisCount 4 = 16 := by
  decide
