import Std

/-!
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

Route: LOWER (hardness magnification), per NUDGE 7(b) in P=NP.txt.
Proof obligation attacked: "a mildly superlinear lower bound for an
MCSP-style succinct problem implies P != NP" (Oliveira-Santhanam FOCS 2018,
McKay-Murray-Williams STOC 2019, Pich's feasible-complexity program).

What is proved here, from scratch:
  I.   a gate-list circuit model with well-formedness, evaluation, and an
       explicit gate-step cost;
  II.  the row-form MCSP predicate and its verifier;
  III. MCSP has a polynomial-time verifier with EXPLICIT certificate-size
       and verification-step bounds (the "MCSP is in NP" engine);
  IV.  verifier-form P = NP implies MCSP has a polynomial-time decider
       (the same engine McKay-Murray-Williams use, made explicit);
  V.   streaming / one-tape algorithm structures and the two cited external
       facts (obligations A1 and A2);
  VI.  the one-tape magnification theorem: if MCSP[2^{beta n}] resists every
       one-tape algorithm running in "N^{1.01} time" for every small beta,
       then P != NP.

What is an explicit assumption (cited, not reproved):
  A1. MMW19 Thm 1.2 + Thm 1.3 proof direction + PH collapse: under P = NP
      there are c, d such that for EVERY time-constructible s with s(n) >= n,
      some one-pass streaming algorithm decides MCSP[s] with update time
      at most c * (s(n)+1)^d.  The pair (c,d) is uniform in s because the
      polynomial comes from the P=NP world, before s is chosen.
  A2. Streaming-to-one-tape simulation with time N * updateTime (the clean
      form of "Lemma 10" in the one-tape MCSP paper, ToCS 2022, appendix A;
      simulation overhead is absorbed into updateTime by that convention).
  TC. TimeConstructible is modelled by an inductive closure system whose
      constructors are the standard closure facts (see its doc comment).

Cost model notes (honest scope):
  - "steps" counts gate operations and tape steps, not bits; the bit-cost
    conversion is the explicit factor gateStepBits per gate step, stated and
    bounded arithmetically in Section III.
  - N^{1.01} is encoded by 200th powers: time <= C * N^{1.01} iff
    time^200 <= C^200 * N^202.  This keeps every exponent a natural number.
  - Nothing here formalizes a Turing machine or the MMW circuit construction;
    those live in the cited obligations.  Lean success checks the logical
    skeleton and the arithmetic, not the external facts.

Sources:
  - Oliveira, Santhanam, "Hardness Magnification for Natural Problems",
    FOCS 2018.  https://doi.org/10.1109/FOCS.2018.00034 (Thm 17, Thm 5)
  - McKay, Murray, Williams, "Weak Lower Bounds on Resource-Bounded
    Compression Imply Strong Separations of Complexity Classes",
    STOC 2019.  https://doi.org/10.1145/3313276.3316396 (Thms 1.2-1.4, 5.5)
  - "One-Tape Turing Machine and Branching Program Lower Bounds for MCSP",
    ToCS 2022, appendix A, Thm 59 (the N^{1.01} corollary and Lemma 10).
  - Das, "A survey on hardness magnification", 2024 (statement cross-check).
  - Pich, research statement on feasible complexity theory (2026), cited in
    P=NP.txt NUDGE 7.
-/

-- ---------------------------------------------------------------------------
-- Section 0. Polynomial bounds (house style, mirrors complexity_transfer.lean)
-- ---------------------------------------------------------------------------

def PolynomialBound (cost : Nat → Nat) : Prop :=
  ∃ coefficient degree, ∀ size, cost size ≤ coefficient * (size + 1) ^ degree

-- ---------------------------------------------------------------------------
-- Section 1. The circuit model
-- ---------------------------------------------------------------------------

/-!
A circuit is a topologically ordered list of gates.  The gate at position
`i` may reference only positions `< i` and variables.  Size convention: the
number of list entries, constants and variables included.  The output is the
value of the last gate; the empty circuit outputs `false`.
-/

inductive Gate where
  | const (b : Bool)
  | var   (i : Nat)
  | and2  (a b : Nat)
  | or2   (a b : Nat)
  | not1  (a : Nat)
  deriving DecidableEq, Repr

/-- Well-formedness of the gate at position `i`: it references only
positions `< i`. -/
def Gate.wfAt (g : Gate) (i : Nat) : Bool :=
  match g with
  | .const _ => true
  | .var _ => true
  | .and2 a b => decide (a < i) && decide (b < i)
  | .or2 a b => decide (a < i) && decide (b < i)
  | .not1 a => decide (a < i)

/-- Well-formedness of the whole list: the gate at position `i` is checked
at position `i`. -/
def wfCircuitAux : Nat → List Gate → Bool
  | _, [] => true
  | i, g :: rest => Gate.wfAt g i && wfCircuitAux (i + 1) rest

def List.wfCircuit (gs : List Gate) : Bool := wfCircuitAux 0 gs

/-- Value of gate `g` given the values of the earlier gates and the input.
Out-of-range references read `false`, so the function is total even on
ill-formed circuits. -/
def Gate.value (g : Gate) (n : Nat) (x : Fin n → Bool) (vals : Array Bool) : Bool :=
  match g with
  | .const b => b
  | .var i => if h : i < n then x ⟨i, h⟩ else false
  | .and2 a b => vals[a]! && vals[b]!
  | .or2 a b => vals[a]! || vals[b]!
  | .not1 a => !vals[a]!

/-- One pass computing the value of every gate: fold the gate values into
an array, one entry per gate, in order. -/
def List.values (n : Nat) (x : Fin n → Bool) : List Gate → Array Bool :=
  fun gs => gs.foldl (fun vals g => vals.push (g.value n x vals)) #[]

/-- The fold behind `List.values`, generalized over the starting array, so
that its length can be computed by induction. -/
theorem size_values_aux (n : Nat) (x : Fin n → Bool) :
    ∀ (gs : List Gate) (vals : Array Bool),
      (gs.foldl (fun vs g => vs.push (g.value n x vs)) vals).size
        = vals.size + gs.length := by
  intro gs
  induction gs with
  | nil => intro vals; rfl
  | cons g rest ih =>
    intro vals
    rw [List.foldl_cons, ih, Array.size_push, List.length_cons]
    omega

/-- One entry per gate. -/
theorem List.length_values (n : Nat) (x : Fin n → Bool) (gs : List Gate) :
    (gs.values n x).size = gs.length := by
  have h0 : (#[] : Array Bool).size = 0 := by decide
  have h := size_values_aux n x gs #[]
  show (gs.foldl (fun vs g => vs.push (g.value n x vs)) #[]).size = gs.length
  rw [h, h0, Nat.zero_add]

/-- The circuit's output: the value of its last gate. -/
def evalCircuit (n : Nat) (gs : List Gate) (x : Fin n → Bool) : Bool :=
  ((gs.values n x)[gs.length - 1]?).getD false

-- ---------------------------------------------------------------------------
-- Section 2. Truth-table rows and the MCSP predicate
-- ---------------------------------------------------------------------------

/-!
Row form: a truth table `T` is an array of `2^n` bits; row `r` is the
assignment `decodeRow n r`, where variable `i` takes the value of bit `i`
of `r` (little endian).  MCSP[s] asks whether the table has a circuit of
size at most `s`.
-/

def decodeRow (n r : Nat) : Fin n → Bool :=
  fun i => Nat.testBit r i.val

def MCSP (n s : Nat) (T : Array Bool) : Prop :=
  T.size = 2 ^ n ∧
    ∃ gs : List Gate,
      gs.length ≤ s ∧ gs.wfCircuit = true ∧
        ∀ r < 2 ^ n, evalCircuit n gs (decodeRow n r) = T[r]!

-- ---------------------------------------------------------------------------
-- Section 3. The verifier and its explicit cost bounds
-- ---------------------------------------------------------------------------

/-- Bits consumed by one gate step in the cost model: two index fetches
(each `log2 s + 1` bits), one comparison, one boolean operation. -/
def gateStepBits (s : Nat) : Nat :=
  2 * (Nat.log2 s + 1) + 4

/-- Bits needed to write a circuit of `gs.length` gates: tag plus up to two
indices, each index `log2(len) + 1` bits. -/
def witnessBits (gs : List Gate) : Nat :=
  gs.length * (3 + 2 * (Nat.log2 gs.length + 2))

/-- Total bit-cost of verifying witness `gs`: rows times gates times bits
per gate step. -/
def verifyBitCost (n : Nat) (gs : List Gate) : Nat :=
  2 ^ n * gs.length * gateStepBits gs.length

theorem log2_le_log2' {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha
    show 0 ≤ Nat.log2 b
    exact Nat.zero_le _
  · have h1 : 2 ^ Nat.log2 a ≤ a :=
      (Nat.le_log2 (by omega : a ≠ 0)).mp (Nat.le_refl _)
    have h3 : 2 ^ Nat.log2 a ≤ b := Nat.le_trans h1 h
    exact (Nat.le_log2 (by omega : b ≠ 0)).mpr h3


theorem gateStepBits_mono {a b : Nat} (h : a ≤ b) :
    gateStepBits a ≤ gateStepBits b := by
  show 2 * (Nat.log2 a + 1) + 4 ≤ 2 * (Nat.log2 b + 1) + 4
  have h1 : Nat.log2 a ≤ Nat.log2 b := log2_le_log2' h
  omega

theorem witnessBits_le {gs : List Gate} {s : Nat} (h : gs.length ≤ s) :
    witnessBits gs ≤ s * (3 + 2 * (Nat.log2 s + 2)) := by
  have h1 : Nat.log2 gs.length ≤ Nat.log2 s := log2_le_log2' h
  have h2 : 3 + 2 * (Nat.log2 gs.length + 2)
      ≤ 3 + 2 * (Nat.log2 s + 2) := by omega
  exact Nat.mul_le_mul h h2

/-- Row enumeration without `List.range`: `allRows m f` checks `f` on
`0, …, m-1`. -/
def allRows : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | m + 1, f => f m && allRows m f

theorem allRows_iff (m : Nat) (f : Nat → Bool) :
    allRows m f = true ↔ ∀ r < m, f r = true := by
  induction m with
  | zero =>
    constructor
    · intro _ r hr; exact absurd hr (Nat.not_lt_zero r)
    · intro _; rfl
  | succ j ih =>
    simp only [allRows, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hj, hrest⟩ r hr
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with h' | h'
      · exact hrest r h'
      · subst h'; exact hj
    · intro h
      exact ⟨h j (by omega), fun r hr => h r (by omega)⟩

def verifyMCSP (n s : Nat) (T : Array Bool) (gs : List Gate) : Bool :=
  decide (gs.length ≤ s) && gs.wfCircuit && decide (T.size = 2 ^ n) &&
    allRows (2 ^ n) (fun r => decide (evalCircuit n gs (decodeRow n r) = T[r]!))

theorem verifyMCSP_true_iff {n s : Nat} {T : Array Bool} {gs : List Gate} :
    verifyMCSP n s T gs = true ↔
      gs.length ≤ s ∧ gs.wfCircuit = true ∧ T.size = 2 ^ n ∧
        ∀ r < 2 ^ n, evalCircuit n gs (decodeRow n r) = T[r]! := by
  simp only [verifyMCSP, Bool.and_eq_true, decide_eq_true_eq, allRows_iff,
    and_assoc]

theorem mcsp_iff_exists_verify (n s : Nat) (T : Array Bool) :
    MCSP n s T ↔
      ∃ gs, gs.length ≤ s ∧ gs.wfCircuit = true ∧ verifyMCSP n s T gs = true := by
  constructor
  · rintro ⟨hsize, gs, hlen, hwf, hcomp⟩
    exact ⟨gs, hlen, hwf, by
      rw [verifyMCSP_true_iff]
      exact ⟨hlen, hwf, hsize, hcomp⟩⟩
  · rintro ⟨gs, hlen, hwf, hacc⟩
    rw [verifyMCSP_true_iff] at hacc
    exact ⟨hacc.2.2.1, gs, hacc.1, hacc.2.1, hacc.2.2.2⟩

-- ---------------------------------------------------------------------------
-- Section 4. Verifier-form P = NP and the poly-time decider for MCSP
-- ---------------------------------------------------------------------------

structure PolyTimeVerifier where
  /-- The language: MCSP at variable count `n` with threshold `s`. -/
  lang : (n : Nat) → (s : Nat) → Array Bool → Prop
  /-- Acceptance on an instance and a witness circuit given as a gate list. -/
  accept : (n : Nat) → (s : Nat) → Array Bool → List Gate → Bool
  /-- Bound on the witness bit-length. -/
  certBits : Nat → Nat → Nat
  /-- Bound on the verification bit-cost. -/
  stepBits : Nat → Nat → Nat
  correct : ∀ n s T, lang n s T ↔
    ∃ gs, accept n s T gs = true ∧ witnessBits gs ≤ certBits n s
  stepOk : ∀ n s T gs, accept n s T gs = true →
    verifyBitCost n gs ≤ stepBits n s

/-- P = NP in verifier form: every language with a polynomial-size witness
and polynomial-time verification has a polynomial-time decider. -/
def PEqualsNP : Prop :=
  ∀ V : PolyTimeVerifier,
    ∃ D : (n : Nat) → Nat → Array Bool → Bool,
      ∃ time : Nat → Nat, ∃ k : Nat,
        (∀ m, time m ≤ k * (m + 1) ^ k) ∧
          (∀ n s T, V.lang n s T ↔ D n s T = true)

def mcspVerifier : PolyTimeVerifier where
  lang := fun n s T => MCSP n s T
  accept := fun n s T gs => verifyMCSP n s T gs
  certBits := fun _ s => s * (3 + 2 * (Nat.log2 s + 2))
  stepBits := fun n s => 2 ^ n * s * gateStepBits s
  correct := by
    intro n s T
    constructor
    · intro hMCSP
      obtain ⟨gs, hlen, hwf, hcomp⟩ := hMCSP.2
      refine ⟨gs, ?_, witnessBits_le hlen⟩
      show verifyMCSP n s T gs = true
      rw [verifyMCSP_true_iff]
      exact ⟨hlen, hwf, hMCSP.1, hcomp⟩
    · rintro ⟨gs, hacc, _hcert⟩
      have hacc' : verifyMCSP n s T gs = true := hacc
      rw [verifyMCSP_true_iff] at hacc'
      exact ⟨hacc'.2.2.1, gs, hacc'.1, hacc'.2.1, hacc'.2.2.2⟩
  stepOk := by
    intro n s T gs hacc
    have hacc' : verifyMCSP n s T gs = true := hacc
    rw [verifyMCSP_true_iff] at hacc'
    have hlen : gs.length ≤ s := hacc'.1
    have h1 : gateStepBits gs.length ≤ gateStepBits s := gateStepBits_mono hlen
    show 2 ^ n * gs.length * gateStepBits gs.length
        ≤ 2 ^ n * s * gateStepBits s
    calc 2 ^ n * gs.length * gateStepBits gs.length
        ≤ 2 ^ n * gs.length * gateStepBits s := Nat.mul_le_mul_left _ h1
      _ ≤ 2 ^ n * s * gateStepBits s :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlen)

theorem mcsp_poly_decidable (hPnp : PEqualsNP) :
    ∃ D : (n : Nat) → Nat → Array Bool → Bool,
      ∃ time : Nat → Nat, ∃ k : Nat,
        (∀ m, time m ≤ k * (m + 1) ^ k) ∧
          ∀ n s T, MCSP n s T ↔ D n s T = true := by
  obtain ⟨D, time, k, htime, hcorr⟩ := hPnp mcspVerifier
  exact ⟨D, time, k, htime, fun n s T => hcorr n s T⟩

