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
-- Section 4. The one-tape machine: finite control and execution relations
-- ---------------------------------------------------------------------------

/-!
### The free-field gap, and the machine that closes it

Every resource bound in this file is a field of a structure: `PEqualsNP`'s
`time`, `StreamingAlgorithm`'s `updateTime`, `OneTapeAlgorithm`'s `steps`, and
(in the public transfer file `complexity_transfer.lean`) `PolynomialDecider`'s
`cost`.  Left abstract, such a field is untethered from the computation it is
supposed to bound: for any Boolean-valued language one can take
`run := language` and `cost := fun _ => 0` and satisfy `correct` and
`costBound` at once, and the composition lemmas then prove facts about an
abstract cost algebra, not about machine time.  This is the operational gap
flagged in review: *a machine-time claim needs an execution relation that ties
each claimed cost to an actual run.*

This section formalizes the smallest machine whose step count is definitional,
a one-tape machine over the Boolean truth-table input, and ties the bounds to
it.  Four constraints close the free-field doors (the two marked [R] are the
re-check's fixes for the toggling / free-run-length satisfiers):

* the control set is FINITE and NONEMPTY [R] -- a bound `states` with
  `statesPos` (`0 < states`, so the start control `0` is legal) and `ctrlOk`
  keeping `delta` inside `[0, states)`, so the control cannot hold an
  unbounded lookup table and `states := 0` (which made `ctrlOk` vacuous) is
  excluded;
* halt controls are ABSORBING [R] -- `haltAbsorb` forces `delta c _ = (c, _, _)`
  for every `1 ≤ c < states`, so halting is terminal and the halt control is
  frozen at the first halt;
* the initializer is a FIXED term -- `startConfig` loads only the truth table
  `T` into cells `0 .. T.size - 1` and starts at control `0`, and `instConfig`
  additionally encodes the instance parameters `n`, `s` (in unary, after `T`),
  so the initializer reads only the instance and cannot write the answer into
  the control;
* `steps` / `time` are the HALTING TIME of that fixed start, tied by `RunsIn`,
  whose prefix condition pins the run-length witness `j` to the FIRST halt.

Each tick also does bounded machine work (`work`), which is what `updateTime`
bounds at the streaming level.  The same `runK` / `HaltsIn` / `RunsIn` package
drops onto the decider level verbatim (Section 10.5), the fix for
`PolynomialDecider`.  Nothing below changes the headline arithmetic:
`core_bound`, `sRat_pow_regime1` and `sRat_pow_regime2` are reused unchanged;
only the meaning of the step field is upgraded from "a free natural number" to
"the halting time of this machine".
-/

/-- Configuration of a one-tape machine: finite control, head position, and the
    tape.  The tape is a semi-infinite Boolean strip; the input truth table is
    loaded into cells `0 .. 2^n - 1` by the initializer.  Control `0` means
    running, `1` accept-halt, `2` reject-halt. -/
structure OTMConfig where
  ctrl : Nat
  head : Nat
  tape : Nat → Bool

/-- A one-tape machine: a FINITE control set of size `states`, a transition
    function `(control, scanned bit) ↦ (next control, head move, written bit)`
    with move `0 = left`, `1 = right`, `2 = stay`, and a bound `work` on the
    machine work of one tick.  `ctrlOk` keeps the next control inside the
    finite set, so the machine is a genuine Turing machine up to encoding (an
    infinite control could still hold a lookup table).  `statesPos` makes the
    start control `0` legal, and `haltAbsorb` makes every halt control
    absorbing: a control `c ≥ 1` maps to itself under every transition, so
    halting is terminal and the control at the first halt is pinned by the
    run -- a machine can no longer toggle between `1` and `2` to encode a
    proof-chosen answer. -/
structure OTM where
  /-- Number of control states; every control value is `< states`. -/
  states : Nat
  /-- Transition: `(control, bit) ↦ (next control, move, written bit)`. -/
  delta : Nat → Bool → Nat × Nat × Bool
  /-- Machine work done in one tick. -/
  work : Nat
  /-- The control set is nonempty: the start control `0` is a legal control. -/
  statesPos : 0 < states
  /-- The control set is finite: `delta` never leaves `[0, states)`. -/
  ctrlOk : ∀ c bit, c < states → (delta c bit).1 < states
  /-- Halt controls are absorbing: `delta c _ = (c, _, _)` for every
      `1 ≤ c < states`.  This is the re-check's fix for the toggling
      satisfiers: once the machine halts, the halt control is frozen, so the
      answer read by `RunsIn` cannot be steered by choosing the run length. -/
  haltAbsorb : ∀ c bit, 1 ≤ c → c < states → (delta c bit).1 = c

/-- One primitive step of the machine. -/
def OTM.tick (m : OTM) (c : OTMConfig) : OTMConfig :=
  let st := m.delta c.ctrl (c.tape c.head)
  { ctrl := st.1
  , head := match st.2.1 with
      | 0 => c.head - 1
      | 1 => c.head + 1
      | _ => c.head
  , tape := fun i => if i = c.head then st.2.2 else c.tape i }

/-- The configuration reached after `k` steps. -/
def OTM.runK (m : OTM) (c : OTMConfig) : Nat → OTMConfig
  | 0 => c
  | k + 1 => OTM.runK m (OTM.tick m c) k

/-- The canonical start configuration for a truth table `T`: cells
    `0 .. T.size - 1` hold `T` (blank `false` beyond), the head is at `0` and
    the control at `0` (running).  It reads ONLY `T` -- it cannot write the
    answer (or any language value) into the control, which is what makes
    `steps` a real halting time rather than a free field. -/
def OTM.startConfig (T : Array Bool) : OTMConfig :=
  { ctrl := 0
  , head := 0
  , tape := fun i => T[i]! }

/-- The length of the encoded instance `(n, s, T)` produced by `instConfig`:
    the `T.size` truth-table cells, a marker, `n` in unary, a marker, and `s`
    in unary. -/
def OTM.instSize (n s : Nat) (T : Array Bool) : Nat :=
  T.size + n + s + 2

/-- The start configuration for a full instance `(n, s, T)`: cells
    `0 .. T.size - 1` hold `T`, then `n` in unary (preceded by a `true`
    marker), then `s` in unary (preceded by a `false` marker); head `0`,
    control `0`.  Used where the machine must read the parameters `n` and `s`
    from the tape (the decider-level tie).  Again it reads only the instance,
    never the answer. -/
def OTM.instConfig (n s : Nat) (T : Array Bool) : OTMConfig :=
  { ctrl := 0
  , head := 0
  , tape := fun i =>
      if i < T.size then T[i]!
      else if i = T.size then true
      else if i < T.size + 1 + n then true
      else if i = T.size + 1 + n then false
      else if i < T.size + 2 + n + s then true
      else false }

/-- The machine halts (accepts or rejects) within `k` steps from `c`. -/
def OTM.HaltsIn (m : OTM) (c : OTMConfig) (k : Nat) : Prop :=
  ∃ j ≤ k, (OTM.runK m c j).ctrl ≠ 0

/-- The machine halts within `k` steps from `c` reading answer `b`
    (accept ⇔ `b`).  `RunsIn` is the execution relation: it ties the budget `k`
    to an actual run of length `j ≤ k`, so `k` can no longer be a free field.
    The witness `j` is not free either: the prefix condition forces `j` to be
    the FIRST halt time of the run, and with `haltAbsorb` the control at `j`
    is frozen (it equals the control at every later step), so the answer `b`
    is determined by `(m, c)` alone.  A proof can no longer choose `j` -- or a
    toggling machine alternating `1` and `2` -- to match a preselected
    answer. -/
def OTM.RunsIn (m : OTM) (c : OTMConfig) (k : Nat) (b : Bool) : Prop :=
  ∃ j ≤ k, (∀ j' < j, (OTM.runK m c j').ctrl = 0) ∧
    (OTM.runK m c j).ctrl ≠ 0 ∧
    ((b = true) ↔ (OTM.runK m c j).ctrl = 1)

/-- Every control encountered along a run stays `< states`: the start control
    is legal (`statesPos` gives `0 < states`) and `ctrlOk` preserves the
    invariant. -/
theorem OTM.runK_ctrl_lt (m : OTM) : ∀ (c : OTMConfig), c.ctrl < m.states →
    ∀ k, (OTM.runK m c k).ctrl < m.states := by
  intro c hc k
  induction k generalizing c with
  | zero => exact hc
  | succ j ih =>
    exact ih (OTM.tick m c) (m.ctrlOk c.ctrl (c.tape c.head) hc)

/-- One tick from a halt control stays at that control (`haltAbsorb`). -/
theorem OTM.tick_ctrl_absorb (m : OTM) (c : OTMConfig)
    (h1 : 1 ≤ c.ctrl) (h2 : c.ctrl < m.states) :
    (OTM.tick m c).ctrl = c.ctrl :=
  m.haltAbsorb c.ctrl (c.tape c.head) h1 h2

/-- Composition of runs: `a + b` steps from `c` equals `b` steps from the
    configuration reached after `a` steps. -/
theorem OTM.runK_add (m : OTM) (c : OTMConfig) (a b : Nat) :
    OTM.runK m c (a + b) = OTM.runK m (OTM.runK m c a) b := by
  induction a generalizing c with
  | zero => simp [OTM.runK]
  | succ i ih =>
    have e : i.succ + b = (i + b).succ := by omega
    rw [e]
    have u1 : OTM.runK m c (i + b).succ = OTM.runK m (OTM.tick m c) (i + b) := rfl
    have u2 : OTM.runK m c i.succ = OTM.runK m (OTM.tick m c) i := rfl
    rw [u1, u2]
    exact ih (OTM.tick m c)

/-- After a halt the control is frozen: `d` steps past the halt carry the same
    control (`haltAbsorb`). -/
theorem OTM.runK_ctrl_halt_eq (m : OTM) (c : OTMConfig) (j : Nat)
    (h1 : 1 ≤ (OTM.runK m c j).ctrl)
    (h2 : (OTM.runK m c j).ctrl < m.states) :
    ∀ d, (OTM.runK m c (j + d)).ctrl = (OTM.runK m c j).ctrl := by
  intro d
  induction d with
  | zero => rfl
  | succ i ih =>
    have e : j + i.succ = (j + i) + 1 := by omega
    rw [e, OTM.runK_add]
    have u : OTM.runK m (OTM.runK m c (j + i)) 1 =
        OTM.tick m (OTM.runK m c (j + i)) := rfl
    rw [u, OTM.tick_ctrl_absorb]
    · exact ih
    · have hih := ih
      omega
    · rw [ih]
      exact h2

/-- The LEAST halt within `k` steps, by strong induction on `k` (written by
    hand because this toolchain has no `Nat.find`): if the machine halts
    somewhere in `[0, k]`, there is a least such `j`, and the control is `0`
    at every step before it. -/
theorem OTM.exists_first_halt (m : OTM) (c : OTMConfig) :
    ∀ k, (∃ j ≤ k, (OTM.runK m c j).ctrl ≠ 0) →
      ∃ j ≤ k, (OTM.runK m c j).ctrl ≠ 0 ∧
        ∀ j' < j, (OTM.runK m c j').ctrl = 0 := by
  intro k
  refine Nat.strongRecOn (motive := fun k =>
    (∃ j ≤ k, (OTM.runK m c j).ctrl ≠ 0) →
    ∃ j ≤ k, (OTM.runK m c j).ctrl ≠ 0 ∧
      ∀ j' < j, (OTM.runK m c j').ctrl = 0) k ?_
  intro k ih h
  obtain ⟨w, hwk, hw⟩ := h
  by_cases hmin : ∀ j' < w, (OTM.runK m c j').ctrl = 0
  · exact ⟨w, hwk, hw, hmin⟩
  · have hex : ∃ j' < w, (OTM.runK m c j').ctrl ≠ 0 := by
      rcases Classical.em
          (∃ j' < w, (OTM.runK m c j').ctrl ≠ 0) with hex | hex
      · exact hex
      · exfalso
        apply hmin
        intro j' hj'
        rcases Classical.em ((OTM.runK m c j').ctrl = 0) with hz | hz
        · exact hz
        · exact absurd ⟨j', hj', hz⟩ hex
    obtain ⟨w', hw'lt, hw'ne⟩ := hex
    obtain ⟨l, hlw', hpl, hminl⟩ := ih w' (by omega) ⟨w', Nat.le_refl _, hw'ne⟩
    exact ⟨l, by omega, hpl, hminl⟩

-- ---------------------------------------------------------------------------
-- Section 5. Verifier-form P = NP and the poly-time decider for MCSP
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
(`certBits` polynomial in the instance size `2^n + s`) and polynomial-time
verification (`stepBits` polynomial) has a polynomial-time decider, and the
decider's runtime is the HALTING TIME of a one-tape machine that reads the
instance.  The `RunsIn` tie is what makes `time` a real run length rather than
a free field: the machine started in `instConfig n s T` makes an actual run
whose FIRST halt is at some `j ≤ time (instSize n s T)` -- the prefix
condition of `RunsIn` pins `j`, and `haltAbsorb` freezes the control there --
and the frozen halt control reads `D n s T`.  Together with `V.correct` /
`V.stepOk` (the verifier's own guarantees, discharged by `mcspVerifier`
below), this is the engine the magnification headline consumes. -/
def PEqualsNP : Prop :=
  ∀ V : PolyTimeVerifier,
    (∃ a da, ∀ n s, V.certBits n s ≤ a * (2 ^ n + s + 1) ^ da) →
      (∃ b db, ∀ n s, V.stepBits n s ≤ b * (2 ^ n + s + 1) ^ db) →
        ∃ D : (n : Nat) → Nat → Array Bool → Bool,
          ∃ m : OTM, ∃ time : Nat → Nat, ∃ k : Nat,
            (∀ ℓ, time ℓ ≤ k * (ℓ + 1) ^ k) ∧
              (∀ n s T, V.lang n s T ↔ D n s T = true) ∧
                (∀ n s T,
                  OTM.RunsIn m (OTM.instConfig n s T)
                    (time (OTM.instSize n s T)) (D n s T))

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

/-- `k ≤ 2^k`: the exponent never outruns the power. -/
theorem le_two_pow (k : Nat) : k ≤ 2 ^ k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have h1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
    calc j.succ ≤ 2 ^ j + 1 := by omega
      _ ≤ 2 ^ j + 2 ^ j := by omega
      _ = 2 ^ j * 2 := by omega
      _ = 2 ^ j.succ := by rw [Nat.pow_succ]

/-- `Nat.log2 s ≤ s`: the binary logarithm never exceeds the number. -/
theorem log2_le_self (s : Nat) : Nat.log2 s ≤ s := by
  rcases Nat.eq_zero_or_pos s with hz | hp
  · subst hz
    exact Nat.zero_le _
  · have h1 : 2 ^ Nat.log2 s ≤ s := (Nat.le_log2 (by omega)).mp (Nat.le_refl _)
    have h2 : Nat.log2 s ≤ 2 ^ Nat.log2 s := le_two_pow _
    omega

/-- `L * (c * L) = c * L^2`, the closing algebra for the witness-bit bound. -/
private theorem mul_L_sq (c L : Nat) : L * (c * L) = c * L ^ 2 := by
  rw [Nat.mul_left_comm L c L, Nat.pow_two]

/-- `(L * L) * (c * L) = c * L^3`, the closing algebra for the step-cost bound. -/
private theorem mul_L_cb (c L : Nat) : (L * L) * (c * L) = c * L ^ 3 := by
  have h3 : L ^ 3 = L * L * L := by rw [Nat.pow_succ, Nat.pow_two]
  rw [h3, Nat.mul_left_comm (L * L) c L]

/-- The witness bit-length of `mcspVerifier` is polynomial in the instance size
`2^n + s`: `certBits n s = s * (7 + 2 log2 s) ≤ 9 * (2^n + s + 1)^2`. -/
theorem mcspVerifier_certBits_poly (n s : Nat) :
    mcspVerifier.certBits n s ≤ 9 * (2 ^ n + s + 1) ^ 2 := by
  show s * (3 + 2 * (Nat.log2 s + 2)) ≤ 9 * (2 ^ n + s + 1) ^ 2
  have hl : Nat.log2 s ≤ s := log2_le_self s
  have hp : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
  have hL : 1 ≤ 2 ^ n + s + 1 := by omega
  have hfac : 3 + 2 * (Nat.log2 s + 2) ≤ 9 * (2 ^ n + s + 1) := by
    have h1 : 3 + 2 * (Nat.log2 s + 2) = 7 + 2 * Nat.log2 s := by omega
    have h2 : Nat.log2 s ≤ 2 ^ n + s + 1 := Nat.le_trans hl (by omega)
    have h3 : 7 ≤ 7 * (2 ^ n + s + 1) := Nat.mul_le_mul_left 7 hL
    omega
  have hs : s ≤ 2 ^ n + s + 1 := by omega
  calc s * (3 + 2 * (Nat.log2 s + 2))
      ≤ s * (9 * (2 ^ n + s + 1)) := Nat.mul_le_mul_left s hfac
    _ ≤ (2 ^ n + s + 1) * (9 * (2 ^ n + s + 1)) := Nat.mul_le_mul_right _ hs
    _ = 9 * (2 ^ n + s + 1) ^ 2 := mul_L_sq 9 (2 ^ n + s + 1)

/-- The verification bit-cost of `mcspVerifier` is polynomial in the instance
size `2^n + s`: `stepBits n s = 2^n * s * gateStepBits s ≤ 8 * (2^n+s+1)^3`. -/
theorem mcspVerifier_stepBits_poly (n s : Nat) :
    mcspVerifier.stepBits n s ≤ 8 * (2 ^ n + s + 1) ^ 3 := by
  show 2 ^ n * s * gateStepBits s ≤ 8 * (2 ^ n + s + 1) ^ 3
  have hl : Nat.log2 s ≤ s := log2_le_self s
  have hp : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
  have hL : 1 ≤ 2 ^ n + s + 1 := by omega
  have hg : gateStepBits s ≤ 8 * (2 ^ n + s + 1) := by
    show 2 * (Nat.log2 s + 1) + 4 ≤ 8 * (2 ^ n + s + 1)
    have h1 : Nat.log2 s ≤ 2 ^ n + s + 1 := Nat.le_trans hl (by omega)
    have h2 : 4 ≤ 4 * (2 ^ n + s + 1) := Nat.mul_le_mul_left 4 hL
    omega
  have h2n : 2 ^ n ≤ 2 ^ n + s + 1 := by omega
  have hs : s ≤ 2 ^ n + s + 1 := by omega
  calc 2 ^ n * s * gateStepBits s
      ≤ (2 ^ n + s + 1) * s * gateStepBits s :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h2n)
    _ ≤ (2 ^ n + s + 1) * (2 ^ n + s + 1) * gateStepBits s :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)
    _ ≤ (2 ^ n + s + 1) * (2 ^ n + s + 1) * (8 * (2 ^ n + s + 1)) :=
        Nat.mul_le_mul_left _ hg
    _ = 8 * (2 ^ n + s + 1) ^ 3 := mul_L_cb 8 (2 ^ n + s + 1)

theorem mcsp_poly_decidable (hPnp : PEqualsNP) :
    ∃ D : (n : Nat) → Nat → Array Bool → Bool,
      ∃ m : OTM, ∃ time : Nat → Nat, ∃ k : Nat,
        (∀ ℓ, time ℓ ≤ k * (ℓ + 1) ^ k) ∧
          (∀ n s T, MCSP n s T ↔ D n s T = true) ∧
            (∀ n s T,
              OTM.RunsIn m (OTM.instConfig n s T)
                (time (OTM.instSize n s T)) (D n s T)) := by
  have hcb : ∃ a da, ∀ n s, mcspVerifier.certBits n s ≤ a * (2 ^ n + s + 1) ^ da :=
    ⟨9, 2, fun n s => mcspVerifier_certBits_poly n s⟩
  have hsb : ∃ b db, ∀ n s, mcspVerifier.stepBits n s ≤ b * (2 ^ n + s + 1) ^ db :=
    ⟨8, 3, fun n s => mcspVerifier_stepBits_poly n s⟩
  obtain ⟨D, m, time, k, htime, hcorr, hrun⟩ := hPnp mcspVerifier hcb hsb
  exact ⟨D, m, time, k, htime, fun n s T => hcorr n s T, hrun⟩

-- ---------------------------------------------------------------------------
-- Section 6. Time-constructibility, streaming and one-tape algorithms
-- ---------------------------------------------------------------------------

/-!
Time-constructibility, modelled by the closure system the argument uses.
Each constructor is a standard fact about the usual notion (a machine writes
the binary representation of `s(n)` in time polynomial in the output size):
from a program for `f` one gets programs for `k * f`, `f + k`, `f / k`,
`2 ^ f`, and `max (f) (g)` with the same guarantee.  See OS18 section 2 and
MMW section 2 for the standard notion this mirrors.
-/
inductive TimeConstructible : (Nat → Nat) → Prop
  | idF : TimeConstructible (fun n => n)
  | constF (k : Nat) : TimeConstructible (fun _ => k)
  | addF {f : Nat → Nat} (k : Nat) :
      TimeConstructible f → TimeConstructible (fun n => f n + k)
  | mulF {f : Nat → Nat} (k : Nat) :
      TimeConstructible f → TimeConstructible (fun n => k * f n)
  | divF {f : Nat → Nat} (k : Nat) :
      TimeConstructible f → TimeConstructible (fun n => f n / k)
  | pow2F {f : Nat → Nat} :
      TimeConstructible f → TimeConstructible (fun n => 2 ^ f n)
  | maxF {f g : Nat → Nat} :
      TimeConstructible f → TimeConstructible g →
        TimeConstructible (fun n => max (f n) (g n))

/-- sRat a b n = max n (2^{ceil(a*n/b)}): the threshold family MCSP[2^{beta n}]
with beta = a/b, ceilings kept inside the natural numbers and padded so that
s(n) >= n, which the streaming construction of obligation A1 requires.
The ceiling is written `(a*n + (b-1))/b` so that it is literally in the
closure system of `TimeConstructible` (no subtraction of a variable). -/
def sRat (a b n : Nat) : Nat :=
  max n (2 ^ ((a * n + (b - 1)) / b))

theorem sRat_timeConstructible (a b : Nat) :
    TimeConstructible (fun n => sRat a b n) := by
  have h1 : TimeConstructible (fun n => a * n) :=
    TimeConstructible.mulF a TimeConstructible.idF
  have h2 : TimeConstructible (fun n => a * n + (b - 1)) :=
    TimeConstructible.addF (b - 1) h1
  have h3 : TimeConstructible (fun n => (a * n + (b - 1)) / b) :=
    TimeConstructible.divF b h2
  have h4 : TimeConstructible (fun n => 2 ^ ((a * n + (b - 1)) / b)) :=
    TimeConstructible.pow2F h3
  have h5 : TimeConstructible (fun n => max n (2 ^ ((a * n + (b - 1)) / b))) :=
    TimeConstructible.maxF TimeConstructible.idF h4
  exact h5

structure StreamingAlgorithm (s : Nat → Nat) where
  /-- Streaming state: a single natural number, so its size is its bit-length.
      (Any computable state can be encoded as a number; `stateBits` bounds the
      encoding -- that is what rules out buffering the whole table.) -/
  init : Nat
  step : Nat → Bool → Nat
  finish : Nat → Bool
  /-- Update time per input bit, indexed by the variable count n. -/
  updateTime : Nat → Nat
  /-- Work done per input bit by `step`: the real per-bit cost. -/
  work : Nat → Nat
  /-- `updateTime` is an upper bound on the per-bit work: the claimed update
      time ties to what `step` actually costs, not a free field. -/
  workOk : ∀ n, work n ≤ updateTime n
  /-- Every bit costs at least one unit of work, so the machine really reads
      the table and `updateTime` cannot be zeroed out. -/
  workPos : ∀ n, 1 ≤ work n
  /-- Bit-length bound on the state: after reading any prefix of the table the
      state is `< 2 ^ stateBits n`.  With `stateBitsOk` this rules out
      buffering the whole table (whose state grows to `2^n` bits) under a
      sub-exponential update-time bound -- the door that made a free
      `updateTime` satisfiable. -/
  stateBits : Nat → Nat
  stateBitsOk : ∀ n, stateBits n ≤ updateTime n
  stateOk : ∀ (n : Nat) (T : Array Bool), T.size = 2 ^ n → ∀ k ≤ T.size,
    (T.take k).foldl step init < 2 ^ stateBits n
  correct : ∀ (n : Nat) (T : Array Bool), T.size = 2 ^ n →
    (finish (T.foldl step init) = true ↔ MCSP n (s n) T)

structure OneTapeAlgorithm (s : Nat → Nat) where
  /-- The one-tape machine that runs the algorithm. -/
  m : OTM
  /-- The step budget: the halting time of `m` started in the canonical
      `startConfig T`, on inputs of length `N = 2^n`. -/
  steps : (N : Nat) → Array Bool → Nat
  /-- The machine halts (accepts or rejects) within `steps (2^n) T` ticks: an
      actual run of length `j ≤ steps` reaches a nonzero halt control.  This
      ties `steps` to a real run of the fixed start, so `steps := 0` is
      impossible (the start control is `0`). -/
  halts : ∀ n T, T.size = 2 ^ n →
    ∃ j ≤ steps (2 ^ n) T,
      (OTM.runK m (OTM.startConfig T) j).ctrl ≠ 0
  /-- The halt control read at the budget `steps (2^n) T` is the MCSP answer. -/
  correct : ∀ n T, T.size = 2 ^ n →
    ((OTM.runK m (OTM.startConfig T) (steps (2 ^ n) T)).ctrl = 1
      ↔ MCSP n (s n) T)

/-- MCSP[s] is decidable by a one-tape algorithm in "C * N^{1.01} time",
encoded by 200th powers so every exponent stays a natural number:
time <= C * N^{1.01} iff time^200 <= C^200 * N^202. -/
def InOneTape101 (s : Nat → Nat) : Prop :=
  ∃ M : OneTapeAlgorithm s, ∃ C n0,
    ∀ n N T, n0 ≤ n → N = 2 ^ n → T.size = N →
      (M.steps N T) ^ 200 ≤ C ^ 200 * N ^ 202

def OneTapeHard101 (s : Nat → Nat) : Prop := ¬ InOneTape101 s

-- ---------------------------------------------------------------------------
-- Section 7. Arithmetic support
-- ---------------------------------------------------------------------------

/-- Ceiling form of division: `n ≤ b * ceil(n / b)`, with the ceiling
written `(n + (b-1)) / b`. -/
theorem mul_sRat_div_ge (n b : Nat) (hb : 0 < b) :
    n ≤ b * ((n + (b - 1)) / b) := by
  have h1 := Nat.div_add_mod (n + (b - 1)) b
  have h2 := Nat.mod_lt (n + (b - 1)) hb
  omega

/-- Companion upper bound `(n + (b-1)) / b * b ≤ n + (b-1)`, in the
commuted form used by the exponent bookkeeping. -/
theorem sRat_div_mul_le (n b : Nat) :
    (n + (b - 1)) / b * b ≤ n + (b - 1) := by
  have h1 := Nat.div_add_mod (n + (b - 1)) b
  have h2 : b * ((n + (b - 1)) / b) = (n + (b - 1)) / b * b := Nat.mul_comm _ _
  omega

/-- `b ≤ (n + (b-1)) / b` whenever `b * b ≤ n`. -/
theorem b_le_div (n b : Nat) (hb : 0 < b) (h : b * b ≤ n) :
    b ≤ (n + (b - 1)) / b := by
  rw [Nat.le_div_iff_mul_le hb]
  omega

/-- Unfolding of `sRat 1` with the `1 * n` normalized to `n`. -/
theorem sRat_one_eq (b n : Nat) :
    sRat 1 b n = max n (2 ^ ((n + (b - 1)) / b)) := by
  show max n (2 ^ ((1 * n + (b - 1)) / b)) = max n (2 ^ ((n + (b - 1)) / b))
  rw [Nat.one_mul]

theorem two_mul_add_one_le_two_pow (m : Nat) : 2 * (4 + m) + 1 ≤ 2 ^ (4 + m) := by
  induction m with
  | zero => decide
  | succ j ih =>
    have e : 4 + (j + 1) = (4 + j) + 1 := by omega
    rw [e]
    have h2 : 2 ≤ 2 ^ (4 + j) := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ (4 + j) := Nat.pow_le_pow_right (by decide) (by omega)
    have hpow : 2 ^ ((4 + j) + 1) = 2 ^ (4 + j) * 2 := Nat.pow_succ _ _
    calc 2 * ((4 + j) + 1) + 1 = (2 * (4 + j) + 1) + 2 := by omega
      _ ≤ 2 ^ (4 + j) + 2 := by omega
      _ ≤ 2 ^ (4 + j) + 2 ^ (4 + j) := by omega
      _ = 2 ^ (4 + j) * 2 := by omega
      _ = 2 ^ ((4 + j) + 1) := hpow.symm

theorem two_pow_ge_sq (k : Nat) (hk : 4 ≤ k) : k * k ≤ 2 ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => decide
  | succ j ih =>
    have e : 4 + (j + 1) = (4 + j) + 1 := by omega
    rw [e]
    have h1 : 2 * (4 + j) + 1 ≤ 2 ^ (4 + j) := two_mul_add_one_le_two_pow j
    have hpow : 2 ^ ((4 + j) + 1) = 2 ^ (4 + j) * 2 := Nat.pow_succ _ _
    have hexp : ((4 + j) + 1) * ((4 + j) + 1)
        = (4 + j) * (4 + j) + (2 * (4 + j) + 1) := by
      have e1 : ((4 + j) + 1) * ((4 + j) + 1)
          = (4 + j) * ((4 + j) + 1) + ((4 + j) + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      have e2 : (4 + j) * ((4 + j) + 1) = (4 + j) * (4 + j) + (4 + j) := by
        rw [Nat.mul_add, Nat.mul_one]
      rw [e1, e2]
      omega
    calc ((4 + j) + 1) * ((4 + j) + 1)
        = (4 + j) * (4 + j) + (2 * (4 + j) + 1) := hexp
      _ ≤ 2 ^ (4 + j) + 2 ^ (4 + j) := by omega
      _ = 2 ^ (4 + j) * 2 := by omega
      _ = 2 ^ ((4 + j) + 1) := hpow.symm

theorem sq_le_two_pow_add_one (b : Nat) (hb : 4 ≤ b) : b * b ≤ 2 ^ (b + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hb
  induction m with
  | zero => decide
  | succ j ih =>
    have e1 : 4 + (j + 1) = (4 + j) + 1 := by omega
    rw [e1]
    have hlin : 2 * (4 + j) + 1 ≤ 2 ^ (4 + j) := two_mul_add_one_le_two_pow j
    have hX : 2 ^ (4 + j) ≤ 2 ^ ((4 + j) + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hpow : 2 ^ (((4 + j) + 1) + 1) = 2 ^ (4 + j) * 2 * 2 := by
      rw [show ((4 + j) + 1) + 1 = (4 + j) + 2 from by omega, Nat.pow_add,
        show (2 : Nat) ^ 2 = 2 * 2 from by decide, ← Nat.mul_assoc]
    have hexp : ((4 + j) + 1) * ((4 + j) + 1)
        = (4 + j) * (4 + j) + (2 * (4 + j) + 1) := by
      have e1 : ((4 + j) + 1) * ((4 + j) + 1)
          = (4 + j) * ((4 + j) + 1) + ((4 + j) + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      have e2 : (4 + j) * ((4 + j) + 1) = (4 + j) * (4 + j) + (4 + j) := by
        rw [Nat.mul_add, Nat.mul_one]
      rw [e1, e2]
      omega
    calc ((4 + j) + 1) * ((4 + j) + 1)
        = (4 + j) * (4 + j) + (2 * (4 + j) + 1) := hexp
      _ ≤ 2 ^ ((4 + j) + 1) + 2 ^ (4 + j) := by omega
      _ ≤ 2 ^ ((4 + j) + 1) + 2 ^ ((4 + j) + 1) := by omega
      _ = 2 ^ ((4 + j) + 1) * 2 := by omega
      _ = 2 ^ (((4 + j) + 1) + 1) := hpow.symm

-- ---------------------------------------------------------------------------
-- Section 8. The two magnification regimes and the core inequality
-- ---------------------------------------------------------------------------

/-- Regime 1 (`n ≥ b*b`, `200*d ≤ b`, `4 ≤ b`): the threshold power
`(sRat 1 b n + 1)^(200*d)` is absorbed into the exponent
`200*d + n + b - 1`. -/
theorem sRat_pow_regime1 (b d n : Nat) (hb : 4 ≤ b) (hdb : 200 * d ≤ b)
    (hn : b * b ≤ n) :
    (sRat 1 b n + 1) ^ (200 * d) ≤ 2 ^ (200 * d + n + b - 1) := by
  have hb0 : 0 < b := by omega
  have hq1 : n ≤ b * ((n + (b - 1)) / b) := mul_sRat_div_ge n b hb0
  have hq2 : b ≤ (n + (b - 1)) / b := b_le_div n b hb0 hn
  have hq4 : 4 ≤ (n + (b - 1)) / b := by omega
  have hqb : (n + (b - 1)) / b * b ≤ n + (b - 1) := sRat_div_mul_le n b
  have hsq : (n + (b - 1)) / b * ((n + (b - 1)) / b)
      ≤ 2 ^ ((n + (b - 1)) / b) := two_pow_ge_sq _ hq4
  have hstep : sRat 1 b n + 1 ≤ 2 ^ ((n + (b - 1)) / b + 1) := by
    rw [sRat_one_eq]
    rcases Nat.le_total n (2 ^ ((n + (b - 1)) / b)) with h | h
    · rw [Nat.max_eq_right h]
      have hpos : 1 ≤ 2 ^ ((n + (b - 1)) / b) := Nat.one_le_two_pow
      have hpow : 2 ^ ((n + (b - 1)) / b + 1)
          = 2 ^ ((n + (b - 1)) / b) * 2 := Nat.pow_succ _ _
      omega
    · rw [Nat.max_eq_left h]
      have hn2 : n ≤ (n + (b - 1)) / b * ((n + (b - 1)) / b) :=
        Nat.le_trans hq1 (Nat.mul_le_mul_right _ hq2)
      have hpos : 1 ≤ 2 ^ ((n + (b - 1)) / b) := Nat.one_le_two_pow
      have hpow : 2 ^ ((n + (b - 1)) / b + 1)
          = 2 ^ ((n + (b - 1)) / b) * 2 := Nat.pow_succ _ _
      omega
  calc (sRat 1 b n + 1) ^ (200 * d)
      ≤ (2 ^ ((n + (b - 1)) / b + 1)) ^ (200 * d) := Nat.pow_le_pow_left hstep _
    _ = 2 ^ (((n + (b - 1)) / b + 1) * (200 * d)) := (Nat.pow_mul _ _ _).symm
    _ = 2 ^ ((n + (b - 1)) / b * (200 * d) + 200 * d) := by
        rw [Nat.add_mul, Nat.one_mul]
    _ ≤ 2 ^ (200 * d + n + b - 1) := by
        apply Nat.pow_le_pow_right (by decide)
        have h5 : (n + (b - 1)) / b * (200 * d)
            ≤ (n + (b - 1)) / b * b := Nat.mul_le_mul_left _ hdb
        omega

/-- Regime 2 (`n < b*b`, `4 ≤ b`): the threshold power is bounded by the
constant exponent `200*d*(b+1)`, independent of `n`. -/
theorem sRat_pow_regime2 (b d n : Nat) (hb : 4 ≤ b) (hn : n < b * b) :
    (sRat 1 b n + 1) ^ (200 * d) ≤ 2 ^ (200 * d * (b + 1)) := by
  have hqle : (n + (b - 1)) / b ≤ b := by
    have hb0 : 0 < b := by omega
    rw [Nat.div_le_iff_le_mul hb0]
    omega
  have hstep : sRat 1 b n + 1 ≤ 2 ^ (b + 1) := by
    rw [sRat_one_eq]
    rcases Nat.le_total n (2 ^ ((n + (b - 1)) / b)) with h | h
    · rw [Nat.max_eq_right h]
      have h1 : 2 ^ ((n + (b - 1)) / b) + 1
          ≤ 2 ^ ((n + (b - 1)) / b + 1) := by
        have hpos : 1 ≤ 2 ^ ((n + (b - 1)) / b) := Nat.one_le_two_pow
        have hpow : 2 ^ ((n + (b - 1)) / b + 1)
            = 2 ^ ((n + (b - 1)) / b) * 2 := Nat.pow_succ _ _
        omega
      have h2 : 2 ^ ((n + (b - 1)) / b + 1) ≤ 2 ^ (b + 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.le_trans h1 h2
    · rw [Nat.max_eq_left h]
      have h1 : n + 1 ≤ b * b := by omega
      have h2 : b * b ≤ 2 ^ b := two_pow_ge_sq b hb
      have h3 : 2 ^ b ≤ 2 ^ (b + 1) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.le_trans (Nat.le_trans h1 h2) h3
  calc (sRat 1 b n + 1) ^ (200 * d)
      ≤ (2 ^ (b + 1)) ^ (200 * d) := Nat.pow_le_pow_left hstep _
    _ = 2 ^ ((b + 1) * (200 * d)) := (Nat.pow_mul _ _ _).symm
    _ = 2 ^ (200 * d * (b + 1)) := by rw [Nat.mul_comm]

/-- Finishing inequality, large-n regime: `N^200 * c^200 * (2^E * N)` is
dominated by `(c * 2^E + 1)^200 * N^202`, i.e. by `C^200 * N^202` for
`C := c * 2^E + 1`. -/
theorem finish_le (c E N : Nat) (hN1 : 0 < N) :
    N ^ 200 * c ^ 200 * (2 ^ E * N) ≤ (c * 2 ^ E + 1) ^ 200 * N ^ 202 := by
  have hC : c ^ 200 * 2 ^ (200 * E) ≤ (c * 2 ^ E + 1) ^ 200 := by
    have h1 : c ^ 200 * 2 ^ (200 * E) = (c * 2 ^ E) ^ 200 := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm E 200]
    rw [h1]
    exact Nat.pow_le_pow_left (by omega) _
  have hE2E : 2 ^ E ≤ 2 ^ (200 * E) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hC' : c ^ 200 * 2 ^ E ≤ (c * 2 ^ E + 1) ^ 200 :=
    Nat.le_trans (Nat.mul_le_mul (Nat.le_refl _) hE2E) hC
  calc N ^ 200 * c ^ 200 * (2 ^ E * N)
      = N ^ 200 * (c ^ 200 * 2 ^ E) * N := by
        simp [Nat.mul_assoc, Nat.mul_comm]
    _ ≤ N ^ 201 * (c * 2 ^ E + 1) ^ 200 * N :=
        Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.pow_le_pow_right hN1 (by omega)) hC')
          (Nat.le_refl _)
    _ = (c * 2 ^ E + 1) ^ 200 * (N ^ 201 * N) := by
        simp [Nat.mul_comm, Nat.mul_left_comm]
    _ = (c * 2 ^ E + 1) ^ 200 * N ^ 202 := by
        rw [show N ^ 201 * N = N ^ 202 from rfl]

/-- Finishing inequality, small-n regime: the constant regime bound
`N^200 * c^200 * 2^(200*d*(b+1))` is also dominated by
`(c * 2^(200*d*(b+1)+b) + 1)^200 * N^202`. -/
theorem finish_le2 (c b d N : Nat) (hN1 : 0 < N) :
    N ^ 200 * c ^ 200 * 2 ^ (200 * d * (b + 1))
      ≤ (c * 2 ^ (200 * d * (b + 1) + b) + 1) ^ 200 * N ^ 202 := by
  have hmid : c ^ 200 * 2 ^ (200 * d * (b + 1))
      ≤ (c * 2 ^ (200 * d * (b + 1) + b) + 1) ^ 200 := by
    have hP : 2 ^ (200 * d * (b + 1)) ≤ 2 ^ (200 * d * (b + 1) + b) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
    have hsq : 2 ^ (200 * d * (b + 1) + b)
        ≤ (2 ^ (200 * d * (b + 1) + b)) ^ 200 := by
      rw [← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    calc c ^ 200 * 2 ^ (200 * d * (b + 1))
        ≤ c ^ 200 * 2 ^ (200 * d * (b + 1) + b) := Nat.mul_le_mul_left _ hP
      _ ≤ c ^ 200 * (2 ^ (200 * d * (b + 1) + b)) ^ 200 :=
          Nat.mul_le_mul_left _ hsq
      _ = (c * 2 ^ (200 * d * (b + 1) + b)) ^ 200 := (Nat.mul_pow _ _ _).symm
      _ ≤ (c * 2 ^ (200 * d * (b + 1) + b) + 1) ^ 200 :=
          Nat.pow_le_pow_left (by omega) _
  calc N ^ 200 * c ^ 200 * 2 ^ (200 * d * (b + 1))
      = N ^ 200 * (c ^ 200 * 2 ^ (200 * d * (b + 1))) := by rw [Nat.mul_assoc]
    _ = (c ^ 200 * 2 ^ (200 * d * (b + 1))) * N ^ 200 := Nat.mul_comm _ _
    _ ≤ (c * 2 ^ (200 * d * (b + 1) + b) + 1) ^ 200 * N ^ 202 :=
        Nat.mul_le_mul hmid (Nat.pow_le_pow_right hN1 (by omega))

/-- Core inequality of the magnification proof.  If the threshold term
`Y n` obeys the regime bound
    `Y(n)^200 ≤ 2^(200*d + n + b - 1)`   (large-n regime) or
    `Y(n)^200 ≤ 2^(200*d*(b+1))`         (small-n regime)
then the one-tape time `N * c * Y(n)` satisfies the `N^{1.01}` budget
`(N * c * Y n)^200 ≤ C^200 * N^202` with `C := c * 2^(200*d*(b+1)+b) + 1`,
for every `N = 2^n`. -/
theorem core_bound (c d b : Nat) (hb : 4 ≤ b)
    (Y : Nat → Nat)
    (hY : ∀ n, (Y n) ^ 200 ≤ 2 ^ (200 * d + n + b - 1) ∨
      (Y n) ^ 200 ≤ 2 ^ (200 * d * (b + 1)))
    (n N : Nat) (hN : N = 2 ^ n) :
    (N * c * Y n) ^ 200 ≤ (c * 2 ^ (200 * d * (b + 1) + b) + 1) ^ 200 * N ^ 202 := by
  have hN1 : 0 < N := by rw [hN]; exact Nat.two_pow_pos n
  have hE2 : 200 * d + b - 1 ≤ 200 * d * (b + 1) + b := by
    have h1 : 200 * d ≤ 200 * d * (b + 1) := by
      calc 200 * d = 200 * d * 1 := (Nat.mul_one _).symm
        _ ≤ 200 * d * (b + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hE2E : 2 ^ (200 * d + b - 1) ≤ 2 ^ (200 * d * (b + 1) + b) :=
    Nat.pow_le_pow_right (by decide) hE2
  have hExpand : (N * c * Y n) ^ 200 = N ^ 200 * c ^ 200 * (Y n) ^ 200 := by
    rw [Nat.mul_pow, Nat.mul_pow]
  rcases hY n with hR1 | hR2
  · calc (N * c * Y n) ^ 200
        = N ^ 200 * c ^ 200 * (Y n) ^ 200 := hExpand
      _ ≤ N ^ 200 * c ^ 200 * 2 ^ (200 * d + n + b - 1) :=
          Nat.mul_le_mul_left _ hR1
      _ = N ^ 200 * c ^ 200 * (2 ^ (200 * d + b - 1) * 2 ^ n) := by
          rw [show 200 * d + n + b - 1 = (200 * d + b - 1) + n from by omega,
            Nat.pow_add]
      _ = N ^ 200 * c ^ 200 * (2 ^ (200 * d + b - 1) * N) := by rw [← hN]
      _ ≤ N ^ 200 * c ^ 200 * (2 ^ (200 * d * (b + 1) + b) * N) :=
          Nat.mul_le_mul (Nat.le_refl _) (Nat.mul_le_mul_right N hE2E)
      _ ≤ (c * 2 ^ (200 * d * (b + 1) + b) + 1) ^ 200 * N ^ 202 :=
          finish_le c (200 * d * (b + 1) + b) N hN1
  · calc (N * c * Y n) ^ 200
        = N ^ 200 * c ^ 200 * (Y n) ^ 200 := hExpand
      _ ≤ N ^ 200 * c ^ 200 * 2 ^ (200 * d * (b + 1)) :=
          Nat.mul_le_mul_left _ hR2
      _ ≤ (c * 2 ^ (200 * d * (b + 1) + b) + 1) ^ 200 * N ^ 202 :=
          finish_le2 c b d N hN1

-- ---------------------------------------------------------------------------
-- Section 9. The external facts and the one-tape magnification theorem
-- ---------------------------------------------------------------------------

/-- Obligation A1 (external, cited).  Under verifier-form P = NP, every
MCSP threshold family `s` that is time-constructible and pointwise at
least `n` has a one-pass streaming decider whose update time is bounded by
a SINGLE polynomial `c * (s n + 1)^d`, uniform in the family: the
polynomial comes from the P = NP world, before the family `s` is chosen.
Source: McKay-Murray-Williams STOC 2019, Thm 1.2 (the streaming
construction for search-MCSP, run with the Σ₃SAT oracle) together with
the Thm 1.3 proof direction (under P = NP the oracle hierarchy collapses,
so the constructed algorithm is unconditional), and the standard
POLY-LEVELING argument; cf. Oliveira-Santhanam FOCS 2018, section 2, and
Pich's feasible-complexity program (P=NP.txt, NUDGE 7). -/
axiom mcsp_streaming_under_PNP (hPnp : PEqualsNP) :
    ∃ c d : Nat, ∀ s : Nat → Nat, TimeConstructible s →
      (∀ n, n ≤ s n) →
      ∃ M : StreamingAlgorithm s,
        ∀ n, M.updateTime n ≤ c * (s n + 1) ^ d

/-- Obligation A2 (external, cited).  The streaming-to-one-tape simulation:
a one-pass streaming machine, whose per-bit update work is bounded by its
`updateTime n` at variable count `n`, is simulated by a concrete one-tape
machine `A.m` reading the `2^n`-bit truth table from the canonical start,
with total step count at most `N * updateTime n` on inputs of length
`N = 2^n`.  The produced `OneTapeAlgorithm` carries the machine, its halt
control reads the MCSP answer at the budget, and `A.halts` ties the budget
to an actual run.  (The simulation overhead is absorbed into the update-time
convention of the ToCS 2022 paper: Lemma 10 and appendix A state the one-tape
bound as `N * updateTime`.) -/
axiom streaming_to_one_tape :
    ∀ (s : Nat → Nat) (M : StreamingAlgorithm s),
      ∃ A : OneTapeAlgorithm s,
        ∀ n T, T.size = 2 ^ n →
          A.steps (2 ^ n) T ≤ 2 ^ n * M.updateTime n

/-!
### The one-tape magnification theorem

Read contrapositively: if `MCSP[2^{beta n}]` (in the `sRat` ceiling
encoding of `beta = 1/b`) has no one-tape algorithm running in
`N^{1.01}` time, for `b` as small as the P = NP world allows, then
`P ≠ NP`.  Constructively: P = NP produces a ONE-TAPE `N^{1.01}`
algorithm for `MCSP[sRat 1 b n]` at `b = 200 * max d 1`, where `(c, d)`
is the uniform polynomial from obligation A1.  Every exponent in the
statement is a natural number; the `1.01` lives in the 200th-power
encoding of `InOneTape101`.
-/

theorem oneTape_magnification (hPnp : PEqualsNP) :
    ∃ b : Nat, 4 ≤ b ∧ InOneTape101 (fun n => sRat 1 b n) := by
  obtain ⟨c, d, hA1⟩ := mcsp_streaming_under_PNP hPnp
  have htc : TimeConstructible (fun n => sRat 1 (200 * max d 1) n) :=
    sRat_timeConstructible 1 (200 * max d 1)
  have hge : ∀ n, n ≤ sRat 1 (200 * max d 1) n := by
    intro n
    show n ≤ max n (2 ^ ((1 * n + (200 * max d 1 - 1)) / (200 * max d 1)))
    exact Nat.le_max_left _ _
  obtain ⟨M, hUpd⟩ := hA1 (fun n => sRat 1 (200 * max d 1) n) htc hge
  -- beta-normalize the update-time bound once, so every later atom matches
  have hUpd' : ∀ n, M.updateTime n
      ≤ c * (sRat 1 (200 * max d 1) n + 1) ^ d := fun n => hUpd n
  obtain ⟨A, hsteps⟩ :=
    streaming_to_one_tape (fun n => sRat 1 (200 * max d 1) n) M
  have hb4 : 4 ≤ 200 * max d 1 := by
    have h1 : 1 ≤ max d 1 := Nat.le_max_right d 1
    omega
  have hdb : 200 * d ≤ 200 * max d 1 :=
    Nat.mul_le_mul_left 200 (Nat.le_max_left d 1)
  -- the regime bound for the threshold term Y(n) = (sRat 1 b n + 1)^d
  have hY : ∀ n, ((sRat 1 (200 * max d 1) n + 1) ^ d) ^ 200
        ≤ 2 ^ (200 * d + n + 200 * max d 1 - 1) ∨
      ((sRat 1 (200 * max d 1) n + 1) ^ d) ^ 200
        ≤ 2 ^ (200 * d * (200 * max d 1 + 1)) := by
    intro n
    by_cases hn : 200 * max d 1 * (200 * max d 1) ≤ n
    · left
      have h := sRat_pow_regime1 (200 * max d 1) d n hb4 hdb hn
      rw [← Nat.pow_mul, Nat.mul_comm d 200]
      exact h
    · right
      have hn' : n < 200 * max d 1 * (200 * max d 1) := by omega
      have h := sRat_pow_regime2 (200 * max d 1) d n hb4 hn'
      rw [← Nat.pow_mul, Nat.mul_comm d 200]
      exact h
  refine ⟨200 * max d 1, hb4, A,
    c * 2 ^ (200 * d * (200 * max d 1 + 1) + 200 * max d 1) + 1, 1, ?_⟩
  intro n N T _hn hN hTsize
  have hcore := core_bound c d (200 * max d 1) hb4
    (fun m => (sRat 1 (200 * max d 1) m + 1) ^ d) hY n N hN
  have h1 : A.steps N T ≤ N * M.updateTime n := by
    rw [hN]
    exact hsteps n T (hTsize.trans hN)
  have h2 : N * M.updateTime n
      ≤ N * (c * (sRat 1 (200 * max d 1) n + 1) ^ d) :=
    Nat.mul_le_mul_left N (hUpd' n)
  have h4 : N * (c * (sRat 1 (200 * max d 1) n + 1) ^ d)
      = N * c * (sRat 1 (200 * max d 1) n + 1) ^ d :=
    (Nat.mul_assoc _ _ _).symm
  rw [h4] at h2
  have h3 : A.steps N T ≤ N * c * (sRat 1 (200 * max d 1) n + 1) ^ d :=
    Nat.le_trans h1 h2
  show (A.steps N T) ^ 200
      ≤ (c * 2 ^ (200 * d * (200 * max d 1 + 1) + 200 * max d 1) + 1) ^ 200
        * N ^ 202
  calc (A.steps N T) ^ 200
      ≤ (N * c * (sRat 1 (200 * max d 1) n + 1) ^ d) ^ 200 :=
          Nat.pow_le_pow_left h3 _
    _ ≤ (c * 2 ^ (200 * d * (200 * max d 1 + 1) + 200 * max d 1) + 1) ^ 200
          * N ^ 202 := hcore

-- ---------------------------------------------------------------------------
-- Section 10. Execution relations: tying the claimed cost to an actual run
-- ---------------------------------------------------------------------------

/-!
### The tied one-tape structure

The machine of Section 4 -- `OTM` with finite control, `tick`, `runK`, the
canonical `startConfig`, and the execution relations `HaltsIn` / `RunsIn` --
is now in place.  This section packages it into the execution-tied one-tape
structure; Section 10.5 does the same at the decider level (the fix for
`PolynomialDecider`).  The free-field doors the review flagged are closed:
`TiedOneTape` carries the machine and starts from the canonical `startConfig T`
(which reads only the truth table), and `steps` is tied to an actual run
through `OTM.RunsIn` -- whose prefix condition pins the run-length witness to
the FIRST halt and whose `haltAbsorb` freezes the halt control -- so `steps`
is a real halting time, not a free natural number.  Nothing below changes the headline arithmetic: `core_bound`,
`sRat_pow_regime1` and `sRat_pow_regime2` are reused unchanged.
-/

/-- A one-tape algorithm whose step bound is the halting time of a concrete
    machine, tied through the execution relation.  `steps (2^n) T` is the
    halting time of `m` started in the canonical `startConfig T`; `ties`
    packages the tie via `OTM.RunsIn`: the machine makes an actual run whose
    FIRST halt (pinned by the prefix condition, frozen by `haltAbsorb`) is at
    some `j ≤ steps`, and the frozen halt control reads the MCSP answer `b`.
    No free `init` and no free `steps`: the start configuration reads only
    `T`, and `steps` is a real run length. -/
structure TiedOneTape (s : Nat → Nat) where
  m : OTM
  steps : (N : Nat) → Array Bool → Nat
  ties : ∀ (n : Nat) (T : Array Bool), T.size = 2 ^ n →
    ∃ b : Bool, (b = true ↔ MCSP n (s n) T) ∧
      OTM.RunsIn m (OTM.startConfig T) (steps (2 ^ n) T) b

/-- The tied analogue of `InOneTape101`: "N^{1.01} time" now means the halting
    time of a real one-tape machine, tied by `TiedOneTape.ties`. -/
def InOneTape101Tied (s : Nat → Nat) : Prop :=
  ∃ M : TiedOneTape s, ∃ C n0,
    ∀ n N T, n0 ≤ n → N = 2 ^ n → T.size = N →
      (M.steps N T) ^ 200 ≤ C ^ 200 * N ^ 202

/-- Obligation A2, tied form (external, cited).  The streaming-to-one-tape
    simulation is carried out by a concrete one-tape machine `T.m` whose
    halting time is `steps`, bounded by `N * updateTime n`; `TiedOneTape.ties`
    ties that bound to an actual run through `OTM.RunsIn`.  Same source as A2
    (ToCS 2022, Lemma 10 and appendix A), with the machine made explicit
    instead of left a free field. -/
axiom streaming_to_one_tape_tied :
    ∀ (s : Nat → Nat) (M : StreamingAlgorithm s),
      ∃ T : TiedOneTape s,
        ∀ n Tarr, Tarr.size = 2 ^ n →
          T.steps (2 ^ n) Tarr ≤ 2 ^ n * M.updateTime n

/-!
### The one-tape magnification theorem, execution-tied

Identical arithmetic to `oneTape_magnification`; the difference is that the
step field bounded at the end is the halting time of the machine produced by
`streaming_to_one_tape_tied`, so the `N^{1.01}` claim is about a real run.
-/

theorem oneTape_magnification_tied (hPnp : PEqualsNP) :
    ∃ b : Nat, 4 ≤ b ∧ InOneTape101Tied (fun n => sRat 1 b n) := by
  obtain ⟨c, d, hA1⟩ := mcsp_streaming_under_PNP hPnp
  have htc : TimeConstructible (fun n => sRat 1 (200 * max d 1) n) :=
    sRat_timeConstructible 1 (200 * max d 1)
  have hge : ∀ n, n ≤ sRat 1 (200 * max d 1) n := fun n =>
    Nat.le_max_left _ _
  obtain ⟨M, hUpd⟩ := hA1 (fun n => sRat 1 (200 * max d 1) n) htc hge
  have hUpd' : ∀ n, M.updateTime n
      ≤ c * (sRat 1 (200 * max d 1) n + 1) ^ d := fun n => hUpd n
  obtain ⟨T, hTsteps⟩ :=
    streaming_to_one_tape_tied (fun n => sRat 1 (200 * max d 1) n) M
  have hb4 : 4 ≤ 200 * max d 1 := by
    have h1 : 1 ≤ max d 1 := Nat.le_max_right d 1
    omega
  have hdb : 200 * d ≤ 200 * max d 1 :=
    Nat.mul_le_mul_left 200 (Nat.le_max_left d 1)
  have hY : ∀ n, ((sRat 1 (200 * max d 1) n + 1) ^ d) ^ 200
        ≤ 2 ^ (200 * d + n + 200 * max d 1 - 1) ∨
      ((sRat 1 (200 * max d 1) n + 1) ^ d) ^ 200
        ≤ 2 ^ (200 * d * (200 * max d 1 + 1)) := by
    intro n
    by_cases hn : 200 * max d 1 * (200 * max d 1) ≤ n
    · left
      have h := sRat_pow_regime1 (200 * max d 1) d n hb4 hdb hn
      rw [← Nat.pow_mul, Nat.mul_comm d 200]
      exact h
    · right
      have hn' : n < 200 * max d 1 * (200 * max d 1) := by omega
      have h := sRat_pow_regime2 (200 * max d 1) d n hb4 hn'
      rw [← Nat.pow_mul, Nat.mul_comm d 200]
      exact h
  refine ⟨200 * max d 1, hb4, T,
    c * 2 ^ (200 * d * (200 * max d 1 + 1) + 200 * max d 1) + 1, 1, ?_⟩
  intro n N Tarr _hn hN hTsize
  have hcore := core_bound c d (200 * max d 1) hb4
    (fun m => (sRat 1 (200 * max d 1) m + 1) ^ d) hY n N hN
  have h1 : T.steps N Tarr ≤ N * M.updateTime n := by
    rw [hN]
    exact hTsteps n Tarr (hTsize.trans hN)
  have h2 : N * M.updateTime n
      ≤ N * (c * (sRat 1 (200 * max d 1) n + 1) ^ d) :=
    Nat.mul_le_mul_left N (hUpd' n)
  have h4 : N * (c * (sRat 1 (200 * max d 1) n + 1) ^ d)
      = N * c * (sRat 1 (200 * max d 1) n + 1) ^ d :=
    (Nat.mul_assoc _ _ _).symm
  rw [h4] at h2
  have h3 : T.steps N Tarr ≤ N * c * (sRat 1 (200 * max d 1) n + 1) ^ d :=
    Nat.le_trans h1 h2
  show (T.steps N Tarr) ^ 200
      ≤ (c * 2 ^ (200 * d * (200 * max d 1 + 1) + 200 * max d 1) + 1) ^ 200
        * N ^ 202
  calc (T.steps N Tarr) ^ 200
      ≤ (N * c * (sRat 1 (200 * max d 1) n + 1) ^ d) ^ 200 :=
          Nat.pow_le_pow_left h3 _
    _ ≤ (c * 2 ^ (200 * d * (200 * max d 1 + 1) + 200 * max d 1) + 1) ^ 200
          * N ^ 202 := hcore

-- ---------------------------------------------------------------------------
-- Section 10.5. The same tie at the decider level (fixes PolynomialDecider)
-- ---------------------------------------------------------------------------

/-!
`complexity_transfer.lean` packages a decider as
```
structure PolynomialDecider (language : List Bool → Bool) where
  run : List Bool → Bool
  cost : List Bool → Nat
  correct : ∀ input, run input = language input
  costBound : PolynomialInputBound cost
```
`run` and `cost` are independent: `run := language`, `cost := fun _ => 0`
satisfies `correct` (by `rfl`) and `costBound` (zero is polynomially bounded),
for ANY Boolean language, so `npToP_of_satInP` concludes a true-but-vacuous
transfer.  Substituting a machine whose halting time IS `cost` closes the gap;
`time T.size` is then tied to a run through `runK` exactly as in `TiedOneTape`.
-/

/-- A language decider with the execution tie built in: `time` is the halting
    time of the machine `m`, not a free field, and every run starts from the
    canonical `OTM.startConfig T` (which reads only `T`).  `halts` says the
    control is nonzero at the budget `time T.size` -- an actual run, so
    `time := 0` is impossible, since the start control is `0` -- and
    `decides` says the halt control at that budget reads the language answer.
    Together they are `OTM.RunsIn` at `k = time T.size`, exported by
    `tiedDecider_runCost`. -/
structure TiedDecider (lang : Nat → Array Bool → Prop) where
  m : OTM
  time : Nat → Nat
  timePoly : ∃ k, ∀ ℓ, time ℓ ≤ k * (ℓ + 1) ^ k
  halts : ∀ (_n : Nat) (T : Array Bool),
    (OTM.runK m (OTM.startConfig T) (time T.size)).ctrl ≠ 0
  decides : ∀ (n : Nat) (T : Array Bool),
    ((OTM.runK m (OTM.startConfig T) (time T.size)).ctrl = 1 ↔ lang n T)

/-- The control of a halt reads `true` exactly when it is the accept control
    `1`: the tiny Boolean bridge between the machine's control and the
    exported `run` of `tiedDecider_runCost`. -/
theorem if_ctrl_eq {b : Nat} :
    ((if b = 1 then true else false) = true ↔ b = 1) := by
  by_cases hb : b = 1
  · rw [ite_eq_left hb]
    exact ⟨fun _ => hb, fun _ => rfl⟩
  · rw [ite_eq_right hb]
    exact ⟨fun h => absurd h (by decide), fun h => absurd h hb⟩

/-- The execution tie is a strengthening, not a different claim: forgetting the
    machine and reading the halt control as the answer exhibits the underlying
    `run`/`cost` pair -- and now, crucially, the `RunsIn` tie itself survives,
    so the exported `cost` is the halting time of an actual run of `D.m`
    (witness `j := time T.size`).  (The converse direction -- a free `cost`
    realized by a machine -- is exactly what the cited obligations supply.) -/
theorem tiedDecider_runCost (lang : Nat → Array Bool → Prop) (D : TiedDecider lang) :
    ∃ run : Nat → Array Bool → Bool, ∃ cost : Nat → Nat,
      (∀ (n : Nat) (T : Array Bool), lang n T ↔ run n T = true) ∧
      (∀ (T : Array Bool), cost T.size = D.time T.size) ∧
        (∀ (n : Nat) (T : Array Bool),
          OTM.RunsIn D.m (OTM.startConfig T) (cost T.size) (run n T)) ∧
          (∃ k, ∀ ℓ, D.time ℓ ≤ k * (ℓ + 1) ^ k) := by
  refine ⟨fun (_n : Nat) (T : Array Bool) =>
      if (OTM.runK D.m (OTM.startConfig T) (D.time T.size)).ctrl = 1
        then true else false,
    D.time, ?_, fun T => rfl, ?_, D.timePoly⟩
  · intro n T
    have hreads := D.decides n T
    show lang n T ↔ (if (OTM.runK D.m (OTM.startConfig T) (D.time T.size)).ctrl = 1
        then true else false) = true
    constructor
    · intro hlang
      rw [ite_eq_left (hreads.mpr hlang)]
    · intro h
      by_cases hlang : lang n T
      · exact hlang
      · have hnot : ¬((OTM.runK D.m (OTM.startConfig T) (D.time T.size)).ctrl = 1) :=
          fun hA => hlang (hreads.mp hA)
        rw [ite_eq_right hnot] at h
        exact absurd h (by decide)
  · intro n T
    -- the FIRST halt of `D.m` on `startConfig T` within the budget
    -- (`halts` guarantees a halt by `time T.size`; `exists_first_halt`
    -- pinches the least one and the prefix before it)
    obtain ⟨j0, hj0k, hj0, hj0min⟩ :=
      OTM.exists_first_halt D.m (OTM.startConfig T) (D.time T.size)
        ⟨D.time T.size, Nat.le_refl _, D.halts n T⟩
    have hpos : 1 ≤ (OTM.runK D.m (OTM.startConfig T) j0).ctrl := by omega
    have hlt : (OTM.runK D.m (OTM.startConfig T) j0).ctrl < D.m.states :=
      OTM.runK_ctrl_lt D.m (OTM.startConfig T)
        (by show (0 : Nat) < D.m.states; exact D.m.statesPos) j0
    -- the halt control at `time T.size` equals the one at the first halt
    -- (`haltAbsorb` freezes it)
    have hfrz : (OTM.runK D.m (OTM.startConfig T) (D.time T.size)).ctrl =
        (OTM.runK D.m (OTM.startConfig T) j0).ctrl := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj0k
      rw [hd]
      exact OTM.runK_ctrl_halt_eq D.m (OTM.startConfig T) j0 hpos hlt d
    refine ⟨j0, hj0k, hj0min, hj0, ?_⟩
    · show ((if (OTM.runK D.m (OTM.startConfig T) (D.time T.size)).ctrl = 1
          then true else false) = true ↔
        (OTM.runK D.m (OTM.startConfig T) j0).ctrl = 1)
      rw [if_ctrl_eq, hfrz]

