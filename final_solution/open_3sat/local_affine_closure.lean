import Std

/-
  Adi (Noor Tauqir): finite-scope affine closure for SAT preprocessing.
  Every emitted equation is checked against the complete local relation.
  This is a sound prepass only, not a solver for unrestricted SAT.
-/
namespace LocalAffineHull

def bitAt (x i : Nat) : Bool := ((x / (2 ^ i)) % 2 == 1)

def dotParity (x coeff width : Nat) : Bool :=
  (List.range width).foldl
    (fun acc i => Bool.xor acc (bitAt x i && bitAt coeff i)) false

def equationValid (rel : Nat → Bool) (width coeff : Nat) (rhs : Bool) : Bool :=
  (List.range (2 ^ width)).all fun x =>
    (!rel x) || decide (dotParity x coeff width = rhs)

def candidates (rel : Nat → Bool) (width : Nat) : List Nat :=
  (List.range (2 ^ (width + 1))).filter fun code =>
    equationValid rel width (code % (2 ^ width))
      ((code / (2 ^ width)) % 2 == 1)

def decodedRhs (code width : Nat) : Bool :=
  (code / (2 ^ width)) % 2 == 1

def decodedCoeff (code width : Nat) : Nat := code % (2 ^ width)

theorem candidate_equation_is_sound
    (rel : Nat → Bool) (width code x : Nat)
    (hcode : code ∈ candidates rel width)
    (hx : x < 2 ^ width)
    (hrel : rel x = true) :
    dotParity x (decodedCoeff code width) width = decodedRhs code width := by
  have hfiltered := List.mem_filter.mp hcode
  have hvalid := hfiltered.2
  have hxmem : x ∈ List.range (2 ^ width) := List.mem_range.mpr hx
  have hall := (List.all_eq_true.mp hvalid) x hxmem
  simp [hrel] at hall
  simpa [decodedCoeff, decodedRhs] using hall

theorem every_valid_equation_is_listed
    (rel : Nat → Bool) (width code : Nat)
    (hbound : code < 2 ^ (width + 1))
    (hvalid : equationValid rel width
      (code % (2 ^ width)) ((code / (2 ^ width)) % 2 == 1) = true) :
    code ∈ candidates rel width := by
  apply List.mem_filter.mpr
  exact ⟨List.mem_range.mpr hbound, hvalid⟩

/-- These six canonical clauses forbid masks 2 through 7, leaving 0 and 1. -/
def forbidden : List Nat := [2, 3, 4, 5, 6, 7]
def localFormula (x : Nat) : Bool := !(forbidden.contains x)
def oldEvenGroup : Bool := [0, 2, 4, 6].all forbidden.contains
def oldOddGroup : Bool := [1, 3, 5, 7].all forbidden.contains

def oldParityDetector : Bool := oldEvenGroup || oldOddGroup

#eval candidates localFormula 3

example : localFormula 0 = true := by decide
example : localFormula 1 = true := by decide
example : localFormula 2 = false := by decide
example : oldParityDetector = false := by decide
example : dotParity 0 2 3 = false := by decide
example : dotParity 1 2 3 = false := by decide
example : dotParity 0 4 3 = false := by decide
example : dotParity 1 4 3 = false := by decide

#print axioms LocalAffineHull.candidate_equation_is_sound
#print axioms LocalAffineHull.every_valid_equation_is_listed
end LocalAffineHull
