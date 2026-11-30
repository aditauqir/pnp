/-
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

Finite truth-table proof for recognizing a 3-variable parity equation.
-/
import Std

namespace XorClauseFamily

def xorBool (left right : Bool) : Bool := decide (left ≠ right)

def parity3 (values : Bool × Bool × Bool) : Bool :=
  xorBool (xorBool values.1 values.2.1) values.2.2

def allTriples : List (Bool × Bool × Bool) :=
  [(false, false, false), (false, false, true),
   (false, true, false), (false, true, true),
   (true, false, false), (true, false, true),
   (true, true, false), (true, true, true)]

/-- A clause is true exactly when its assignment differs from the one it forbids. -/
def differs (assignment forbidden : Bool × Bool × Bool) : Bool :=
  decide (assignment.1 ≠ forbidden.1) ||
  decide (assignment.2.1 ≠ forbidden.2.1) ||
  decide (assignment.2.2 ≠ forbidden.2.2)

/-- Use one clause to forbid each triple whose parity is not the requested bit. -/
def parityClauseFamilySat (rhs : Bool) (assignment : Bool × Bool × Bool) : Bool :=
  allTriples.all fun forbidden =>
    if parity3 forbidden != rhs then differs assignment forbidden else true

theorem four_clauses_are_exactly_xor (rhs a b c : Bool) :
    parityClauseFamilySat rhs (a, b, c) = (parity3 (a, b, c) == rhs) := by
  cases rhs <;> cases a <;> cases b <;> cases c <;> decide

end XorClauseFamily

#print axioms XorClauseFamily.four_clauses_are_exactly_xor
