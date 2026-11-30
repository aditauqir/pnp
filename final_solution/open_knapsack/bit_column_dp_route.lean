import Std

/-!
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License v3.0.

# Bit-column carry DP route

Status: OPEN. This rejects two simple bit-column DP ideas. It is not an
algorithm for all Knapsack, and it does not prove a lower bound for all
algorithms.

## The tempting DP

For subset sum, process binary columns from low to high. At column j, let d_j
be the number of items whose weight has a 1 in that column. A tempting state
stores only the carry c. It chooses an integer r from 0 through d_j and checks
that c+r has the target's bit at j. This is not exact: the r choices at
separate columns must refer to the same selected items.

The theorem below checks a false positive. For weights 3 (binary 11) and 4
(binary 100), target 5 (binary 101), independent column choices 1, 0, 1 all
have carry 0 and match the target bits. But no subset has sum 5.

## What an exact column state must remember

For j divisible by 4, put k=j/2 and use these 2j items:

* p_i = 1 + 2^(j+i), for 0 <= i < j;
* q_i = 2^(j+i), for 0 <= i < j.

Set target T = k + 2^j(2^j - 1). Consider the first bit, bit 0. Any k of the p
items contribute k there. Since k is even, all these choices have the same
output bit 0 and carry k/2. There are binomial(j,k) such choices.

Their still-unread contributions are different: choosing indices S among the
p items leaves high contribution 2^j * sum_{i in S} 2^i. The q items can
represent every multiple 2^j*r for 0 <= r < 2^j. So the complementary q
subset with r = 2^j - 1 - sum_{i in S} 2^i completes each S to T. If S and S'
differ, the complement for S does not complete S', since binary subset sums
of 1,2,4,... are unique. Thus these prefix choices leave
binomial(j,j/2) different exact residual functions, despite having the same
carry.

Each item has O(j) input bits, so the full input length L is Theta(j^2).
Also binomial(j,j/2) >= 2^j/(j+1), which is superpolynomial in L. Therefore a
column-by-column exact DP that represents each different residual function by
a separate state can need superpolynomially many states. This does not rule
out a different exact representation or a different algorithm.

The small Lean theorem below checks the j=4 instance: six two-item prefixes
have the same carry and six different suffix behaviors. The asymptotic bound
above follows from the displayed family and the central-binomial estimate.

A Rust arithmetic probe outside the repo is at
`/Users/aditauqir/Code/pnp-check/knapsack_bit_column_probe.rs`. It checked the
false positive and counted these residuals for j=4,8,12,16,20. At j=20 it
found 184,756 distinct same-carry residuals with only 1,260 item and target
bits. These are finite checks; the formula above gives the general count.

Next, any attempt to improve this route must keep item choices consistent
across all the bits of each weight, while avoiding a separate state for every
residual subset sum. The folder stays open.
-/

def subsetSums : List Nat → List Nat
  | [] => [0]
  | weight :: rest => subsetSums rest ++ (subsetSums rest).map (· + weight)

def columnChoiceWorks (carry chosen : Nat) (targetBit : Bool) (nextCarry : Nat) : Prop :=
  (carry + chosen) % 2 = (if targetBit then 1 else 0) ∧
  (carry + chosen) / 2 = nextCarry

theorem independent_column_choices_can_lie :
    columnChoiceWorks 0 1 true 0 ∧
    columnChoiceWorks 0 0 false 0 ∧
    columnChoiceWorks 0 1 true 0 ∧
    5 ∉ subsetSums [3, 4] := by
  simp [columnChoiceWorks, subsetSums]

def pairSubsets4 : List (List Nat) :=
  [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]]

def sumBy (f : Nat → Nat) (indices : List Nat) : Nat :=
  (indices.map f).sum

def complement4 (selected : List Nat) : List Nat :=
  (List.range 4).filter (fun index => !(selected.contains index))

def prefixWeight4 (index : Nat) : Nat := 1 + 2 ^ (4 + index)

def suffixWeight4 (index : Nat) : Nat := 2 ^ (4 + index)

def residualAccepts4 (leftChoices rightChoices : List Nat) : Bool :=
  decide (sumBy prefixWeight4 leftChoices + sumBy suffixWeight4 rightChoices = 242)

theorem all_pair_prefixes_share_first_carry :
    ∀ selected, selected ∈ pairSubsets4 →
      selected.length = 2 ∧ columnChoiceWorks 0 selected.length false 1 := by
  intro selected hselected
  simp [pairSubsets4] at hselected
  rcases hselected with h | h | h | h | h | h <;> subst selected <;>
    simp [columnChoiceWorks]

theorem all_pair_prefixes_have_completions :
    ∀ selected, selected ∈ pairSubsets4 →
      residualAccepts4 selected (complement4 selected) = true := by
  decide

theorem pair_prefixes_have_different_residuals :
    ∀ left, left ∈ pairSubsets4 →
    ∀ right, right ∈ pairSubsets4 → left ≠ right →
      residualAccepts4 left (complement4 left) = true ∧
      residualAccepts4 right (complement4 left) = false := by
  decide

#print axioms independent_column_choices_can_lie
#print axioms all_pair_prefixes_share_first_carry
#print axioms all_pair_prefixes_have_completions
#print axioms pair_prefixes_have_different_residuals
