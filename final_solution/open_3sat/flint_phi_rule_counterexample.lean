/-!
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.
-/
-- SPDX-License-Identifier: AGPL-3.0-only

/- A finite model of the written Phi rule in Flint et al. arXiv:1903.10081v9.
   It checks one 11-clause formula, the paper's initial edge sequences,
   local LCR/KK closure, and the resulting S-set comparison. A corrected
   both-outside rule needs separate checking. -/
namespace FlintPhiWitness

structure Lit where
  var : Fin 9
  positive : Bool
  deriving DecidableEq, Repr

structure Clause where
  a : Lit
  b : Lit
  c : Lit
  deriving DecidableEq, Repr

abbrev Seq := Fin 11 → Fin 3 → Bool

def eqB {α : Type} [DecidableEq α] (a b : α) : Bool := decide (a = b)
def neqB {α : Type} [DecidableEq α] (a b : α) : Bool := !(eqB a b)

def posLit (v : Fin 9) : Lit := ⟨v, true⟩
def negLit (v : Fin 9) : Lit := ⟨v, false⟩
def opposite (l : Lit) : Lit := ⟨l.var, !l.positive⟩

def clauseAt (i : Fin 11) : Clause :=
  match i.val with
  | 0  => ⟨posLit 0, posLit 2, posLit 4⟩
  | 1  => ⟨posLit 1, posLit 5, posLit 6⟩
  | 2  => ⟨posLit 2, negLit 0, negLit 1⟩
  | 3  => ⟨negLit 2, posLit 7, posLit 8⟩
  | 4  => ⟨posLit 3, negLit 0, negLit 1⟩
  | 5  => ⟨negLit 3, posLit 0, posLit 1⟩
  | 6  => ⟨negLit 4, posLit 0, posLit 1⟩
  | 7  => ⟨negLit 5, posLit 0, posLit 1⟩
  | 8  => ⟨negLit 6, posLit 0, posLit 1⟩
  | 9  => ⟨negLit 7, posLit 0, posLit 1⟩
  | _  => ⟨negLit 8, posLit 0, posLit 1⟩

def literalAt (c : Fin 11) (p : Fin 3) : Lit :=
  match p.val with
  | 0 => (clauseAt c).a
  | 1 => (clauseAt c).b
  | _ => (clauseAt c).c

def cells : List (Fin 11) := [0,1,2,3,4,5,6,7,8,9,10]
def positions : List (Fin 3) := [0,1,2]
def variables : List (Fin 9) := [0,1,2,3,4,5,6,7,8]

def assignment (v : Fin 9) : Bool :=
  eqB v 0 || eqB v 1 || eqB v 2 || eqB v 3 || eqB v 7

def evalLit (l : Lit) : Bool :=
  if l.positive then assignment l.var else !(assignment l.var)

def clauseSatisfied (c : Clause) : Bool :=
  evalLit c.a || evalLit c.b || evalLit c.c

def formulaSat : Bool := cells.all fun i => clauseSatisfied (clauseAt i)

theorem formula_is_satisfiable : formulaSat = true := by decide

def occurs (l : Lit) : Bool :=
  cells.any fun c => positions.any fun p => eqB (literalAt c p) l

def formulaBipolar : Bool :=
  variables.all fun v => occurs (posLit v) && occurs (negLit v)

theorem formula_has_no_pure_literals : formulaBipolar = true := by decide

def clauseDistinct (c : Clause) : Bool :=
  (neqB c.a.var c.b.var) && (neqB c.a.var c.c.var) && (neqB c.b.var c.c.var)

def clauseNoOpposite (c : Clause) : Bool :=
  !(eqB c.a.var c.b.var && neqB c.a.positive c.b.positive) &&
  !(eqB c.a.var c.c.var && neqB c.a.positive c.c.positive) &&
  !(eqB c.b.var c.c.var && neqB c.b.positive c.c.positive)

def clausesDistinctAndNonQuantum : Bool :=
  cells.all fun i => clauseDistinct (clauseAt i) && clauseNoOpposite (clauseAt i)

def clausesUnique : Bool :=
  cells.all fun i => cells.all fun j =>
    if eqB i j then true else neqB (clauseAt i) (clauseAt j)

theorem clauses_have_width_three_distinct_vars_no_quantum :
    clausesDistinctAndNonQuantum = true := by decide
theorem clauses_are_unique : clausesUnique = true := by decide

def edgeBit (i : Fin 11) (pi : Fin 3) (j : Fin 11) (pj : Fin 3)
    (c : Fin 11) (p : Fin 3) : Bool :=
  let x := literalAt i pi
  let y := literalAt j pj
  if eqB c i then eqB p pi
  else if eqB c j then eqB p pj
  else neqB (literalAt c p) (opposite x) && neqB (literalAt c p) (opposite y)

def liveCount (seq : Seq) (c : Fin 11) : Nat :=
  (if seq c 0 then 1 else 0) +
  (if seq c 1 then 1 else 0) +
  (if seq c 2 then 1 else 0)

def singletonAt (seq : Seq) (c : Fin 11) (p : Fin 3) : Bool :=
  seq c p && (eqB (liveCount seq c) 1)

def removedByLCR (seq : Seq) (c : Fin 11) (p : Fin 3) : Bool :=
  cells.any fun d => positions.any fun q =>
    singletonAt seq d q && eqB (literalAt c p) (opposite (literalAt d q))

def lcrStep (seq : Seq) : Seq :=
  fun c p => seq c p && !(removedByLCR seq c p)

def lcrIter : Nat → Seq → Seq
  | 0, seq => seq
  | n + 1, seq => lcrIter n (lcrStep seq)

def lcrClose (seq : Seq) : Seq := lcrIter 33 seq

def kk (seq : Seq) : Bool :=
  cells.all fun c => positions.any fun p => seq c p

def lcrCompliant (seq : Seq) : Bool :=
  cells.all fun c => positions.all fun p =>
    if singletonAt seq c p then
      cells.all fun d => positions.all fun q =>
        if eqB (literalAt d q) (opposite (literalAt c p)) then !seq d q else true
    else true

def target : Seq := lcrClose (edgeBit 0 0 1 0)
def support (p q : Fin 3) : Seq := lcrClose (edgeBit 2 p 4 q)
def meet (p q : Fin 3) : Seq :=
  lcrClose (fun c r => target c r && support p q c r)

theorem target_survives_kk : kk target = true := by decide
theorem target_is_lcr_compliant : lcrCompliant target = true := by decide
theorem zw_support_survives_kk : kk (support 0 0) = true := by decide
theorem zw_support_is_lcr_compliant : lcrCompliant (support 0 0) = true := by decide
theorem zw_meet_survives_kk : kk (meet 0 0) = true := by decide
theorem zw_meet_is_lcr_compliant : lcrCompliant (meet 0 0) = true := by decide

def endpointCell (c : Fin 11) : Bool := eqB c 0 || eqB c 1 || eqB c 2 || eqB c 4
def z : Lit := posLit 2
def nz : Lit := negLit 2

def zeroOccurrence (seq : Seq) (l : Lit) : Bool :=
  cells.any fun c => positions.any fun p =>
    eqB (literalAt c p) l && !(seq c p)

def zeroOutside (seq : Seq) (l : Lit) : Bool :=
  cells.any fun c => positions.any fun p =>
    eqB (literalAt c p) l && !(seq c p) && !(endpointCell c)

def phiWritten (seq : Seq) : Bool :=
  zeroOccurrence seq z && zeroOccurrence seq nz &&
    (zeroOutside seq z || zeroOutside seq nz)

def phiBothOutside (seq : Seq) : Bool :=
  zeroOccurrence seq z && zeroOccurrence seq nz &&
    zeroOutside seq z && zeroOutside seq nz

theorem written_phi_condition_holds : phiWritten (meet 0 0) = true := by decide
theorem both_outside_justification_fails : phiBothOutside (meet 0 0) = false := by decide

def endpointChoices : List (Fin 3 × Fin 3) :=
  positions.flatMap fun p => positions.map fun q => (p, q)

def liveSupports : List (Fin 3 × Fin 3) :=
  endpointChoices.filter fun choice => kk (meet choice.1 choice.2)

theorem only_zw_supports_target : liveSupports = [(0, 0)] := by decide

def afterPhiSupports : List (Fin 3 × Fin 3) :=
  liveSupports.filter fun choice => !(phiWritten (meet choice.1 choice.2))

theorem written_phi_removes_every_support : afterPhiSupports = [] := by decide

theorem target_keeps_x_and_y_endpoints : target 0 0 && target 1 0 = true := by decide
theorem support_keeps_z_and_w_endpoints :
    support 0 0 2 0 && support 0 0 4 0 = true := by decide

-- One selected true literal in each clause gives a concrete complete clique.
def chosenPosition (c : Fin 11) : Fin 3 :=
  match c.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 1
  | 4 => 0
  | _ => 1

def choiceTrueInEveryClause : Bool :=
  cells.all fun c => evalLit (literalAt c (chosenPosition c))

theorem selected_literals_satisfy_every_clause :
    choiceTrueInEveryClause = true := by decide

def everyPairEdgeContainsChoice : Bool :=
  cells.all fun i => cells.all fun j =>
    if i.val < j.val then
      cells.all fun c =>
        edgeBit i (chosenPosition i) j (chosenPosition j)
          c (chosenPosition c)
    else true

theorem satisfying_choice_survives_every_initial_edge :
    everyPairEdgeContainsChoice = true := by decide

-- A second comparison uses disjoint clause pairs and a different model.
def altTarget : Seq := lcrClose (edgeBit 0 1 1 1)
def altSupport : Seq := lcrClose (edgeBit 2 1 3 1)
def altMeet : Seq := lcrClose (fun c p => altTarget c p && altSupport c p)

def altEndpointCell (c : Fin 11) : Bool :=
  eqB c 0 || eqB c 1 || eqB c 2 || eqB c 3

def altZeroOutside (seq : Seq) (lit : Lit) : Bool :=
  cells.any fun c => positions.any fun p =>
    eqB (literalAt c p) lit && !(seq c p) && !altEndpointCell c

def altPhiWritten (seq : Seq) : Bool :=
  zeroOccurrence seq (posLit 1) && zeroOccurrence seq (negLit 1) &&
    (altZeroOutside seq (posLit 1) || altZeroOutside seq (negLit 1))

def altPhiBothOutside (seq : Seq) : Bool :=
  zeroOccurrence seq (posLit 1) && zeroOccurrence seq (negLit 1) &&
    altZeroOutside seq (posLit 1) && altZeroOutside seq (negLit 1)

def altAssignment (v : Fin 9) : Bool :=
  eqB v 1 || eqB v 2 || eqB v 5 || eqB v 7

def altEvalLit (lit : Lit) : Bool :=
  if lit.positive then altAssignment lit.var else !altAssignment lit.var

def altSelectionIn (seq : Seq) : Bool := cells.all fun c =>
  positions.any fun p => seq c p && altEvalLit (literalAt c p)

theorem alt_formula_is_satisfiable : cells.all (fun c =>
    let cl := clauseAt c
    let eval (lit : Lit) :=
      if lit.positive then altAssignment lit.var else !altAssignment lit.var
    eval cl.a || eval cl.b || eval cl.c) = true := by decide

theorem alt_intersection_contains_satisfying_selection :
    kk altMeet && altSelectionIn altMeet = true := by decide

theorem alt_endpoint_filter_both_ways :
    altSupport 0 1 && altSupport 1 1 && altTarget 2 1 && altTarget 3 1 = true := by decide

theorem alt_phi_written_fires : altPhiWritten altMeet = true := by decide
theorem alt_phi_both_outside_does_not_fire : altPhiBothOutside altMeet = false := by decide
theorem alt_y_zero_is_in_endpoint_cell : altMeet 1 0 = false := by decide
theorem alt_only_negative_y_zero_is_outside :
    altZeroOutside altMeet (posLit 1) = false &&
      altZeroOutside altMeet (negLit 1) = true := by decide

end FlintPhiWitness

#print axioms FlintPhiWitness.alt_intersection_contains_satisfying_selection
#print axioms FlintPhiWitness.alt_phi_written_fires
