-- SPDX-License-Identifier: AGPL-3.0-only
-- Copyright (C) 2026 Adi (Noor Tauqir)
import Std

namespace RenamableHorn

def flipAssignment {n : Nat} (flips assignment : Fin n → Bool) : Fin n → Bool :=
  fun i => if flips i then !(assignment i) else assignment i

def flipLiteral {n : Nat} (flips : Fin n → Bool)
    (literal : Fin n × Bool) : Fin n × Bool :=
  (literal.1, if flips literal.1 then !literal.2 else literal.2)

def flippedPositive {n : Nat} (flips : Fin n → Bool)
    (literal : Fin n × Bool) : Bool :=
  if flips literal.1 then !literal.2 else literal.2

def literalSat {n : Nat} (assignment : Fin n → Bool) (literal : Fin n × Bool) : Bool :=
  assignment literal.1 == literal.2

def clauseSat {n : Nat} (assignment : Fin n → Bool) : List (Fin n × Bool) → Bool
  | [] => false
  | literal :: rest => literalSat assignment literal || clauseSat assignment rest

def formulaSat {n : Nat} (assignment : Fin n → Bool) : List (List (Fin n × Bool)) → Bool
  | [] => true
  | clause :: rest => clauseSat assignment clause && formulaSat assignment rest

theorem flip_literal_sat {n : Nat} (flips assignment : Fin n → Bool)
    (literal : Fin n × Bool) :
    literalSat assignment literal =
      literalSat (flipAssignment flips assignment) (flipLiteral flips literal) := by
  cases hf : flips literal.1 <;> cases ha : assignment literal.1 <;>
    cases hs : literal.2 <;> simp [literalSat, flipAssignment, flipLiteral, hf, ha, hs]

theorem flip_clause_sat {n : Nat} (flips assignment : Fin n → Bool)
    (clause : List (Fin n × Bool)) :
    clauseSat assignment clause =
      clauseSat (flipAssignment flips assignment) (clause.map (flipLiteral flips)) := by
  induction clause with
  | nil => rfl
  | cons literal rest ih =>
      change (literalSat assignment literal || clauseSat assignment rest) =
        (literalSat (flipAssignment flips assignment) (flipLiteral flips literal) ||
          clauseSat (flipAssignment flips assignment) (rest.map (flipLiteral flips)))
      rw [flip_literal_sat, ih]

theorem flip_formula_sat {n : Nat} (flips assignment : Fin n → Bool)
    (clauses : List (List (Fin n × Bool))) :
    formulaSat assignment clauses =
      formulaSat (flipAssignment flips assignment) (clauses.map (List.map (flipLiteral flips))) := by
  induction clauses with
  | nil => rfl
  | cons clause rest ih =>
      change (clauseSat assignment clause && formulaSat assignment rest) =
        (clauseSat (flipAssignment flips assignment) (clause.map (flipLiteral flips)) &&
          formulaSat (flipAssignment flips assignment) (rest.map (List.map (flipLiteral flips)))
        )
      rw [flip_clause_sat, ih]

theorem flip_assignment_involutive {n : Nat} (flips assignment : Fin n → Bool) :
    flipAssignment flips (flipAssignment flips assignment) = assignment := by
  funext i
  cases h : flips i <;> simp [flipAssignment, h]

theorem renaming_preserves_sat {n : Nat} (flips : Fin n → Bool)
    (clauses : List (List (Fin n × Bool))) :
    (∃ assignment, formulaSat assignment clauses = true) ↔
      (∃ assignment, formulaSat assignment (clauses.map (List.map (flipLiteral flips))) = true) := by
  constructor
  · rintro ⟨assignment, h⟩
    refine ⟨flipAssignment flips assignment, ?_⟩
    have equality := flip_formula_sat flips assignment clauses
    rw [h] at equality
    exact equality.symm
  · rintro ⟨assignment, h⟩
    refine ⟨flipAssignment flips assignment, ?_⟩
    have equality := flip_formula_sat flips (flipAssignment flips assignment) clauses
    rw [flip_assignment_involutive] at equality
    exact equality.trans h

theorem pair_constraint_keeps_horn {n : Nat} (flips : Fin n → Bool)
    (left right : Fin n × Bool) :
    clauseSat flips [left, right] =
      !(flippedPositive flips left && flippedPositive flips right) := by
  cases hfl : flips left.1 <;> cases hfr : flips right.1 <;>
    cases hsl : left.2 <;> cases hsr : right.2 <;>
      simp [clauseSat, literalSat, flippedPositive, hfl, hfr, hsl, hsr]

end RenamableHorn

#print axioms RenamableHorn.renaming_preserves_sat
#print axioms RenamableHorn.pair_constraint_keeps_horn
