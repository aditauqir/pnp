import Std

/-!
Small exact check of a fractional-knapsack false positive.

The three items have weight = value = 4, 5, 6; capacity and target are 7.
The fractional assignment (0, 1/5, 1) reaches value 7 exactly. No 0/1
assignment reaches target 7. Thus the fractional relaxation is a valid upper
bound, but equality with the threshold does not decide the integer problem.
-/

def integralWeight (take4 take5 take6 : Bool) : Nat :=
  (if take4 then 4 else 0) + (if take5 then 5 else 0) + (if take6 then 6 else 0)

def integralValue (take4 take5 take6 : Bool) : Nat :=
  (if take4 then 4 else 0) + (if take5 then 5 else 0) + (if take6 then 6 else 0)

theorem no_integral_solution_reaches_7 :
    ¬ ∃ take4 take5 take6 : Bool,
      integralWeight take4 take5 take6 ≤ 7 ∧
        7 ≤ integralValue take4 take5 take6 := by
  decide

theorem integral_solution_reaches_6 :
    integralWeight false false true ≤ 7 ∧
      integralValue false false true = 6 := by
  decide

/- Each argument stores five times the fractional amount. -/
def fractionalFeasibleFifths (take4 take5 take6 : Nat) : Prop :=
  take4 ≤ 5 ∧ take5 ≤ 5 ∧ take6 ≤ 5 ∧
  4 * take4 + 5 * take5 + 6 * take6 ≤ 35

def fractionalValueFifths (take4 take5 take6 : Nat) : Nat :=
  4 * take4 + 5 * take5 + 6 * take6

theorem fractional_solution_reaches_7 :
    fractionalFeasibleFifths 0 1 5 ∧
      35 ≤ fractionalValueFifths 0 1 5 := by
  change (0 ≤ 5 ∧ 1 ≤ 5 ∧ 5 ≤ 5 ∧ 4 * 0 + 5 * 1 + 6 * 5 ≤ 35) ∧
    35 ≤ 4 * 0 + 5 * 1 + 6 * 5
  decide
