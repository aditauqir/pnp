import Std

/-!
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

This checks the conditions for a TSP tour certificate and its cost bound.
The Rust search uses a separate exponential Held-Karp recurrence.
-/

/-- Every earlier vertex differs from every vertex after it. -/
def uniqueTour : List Nat → Prop
  | [] => True
  | vertex :: rest => (∀ other ∈ rest, vertex ≠ other) ∧ uniqueTour rest

/-- Boolean duplicate check used by the certificate verifier. -/
def noDuplicateVertices : List Nat → Bool
  | [] => true
  | vertex :: rest =>
      rest.all (fun other => decide (vertex ≠ other)) &&
        noDuplicateVertices rest

theorem noDuplicateVertices_correct (tour : List Nat) :
    noDuplicateVertices tour = true ↔ uniqueTour tour := by
  induction tour with
  | nil => simp [noDuplicateVertices, uniqueTour]
  | cons vertex rest inductionHypothesis =>
      simp [noDuplicateVertices, uniqueTour, inductionHypothesis]

/-- Check every listed city is inside the input graph. -/
def allVerticesInRange (n : Nat) (tour : List Nat) : Bool :=
  tour.all (fun vertex => decide (vertex < n))

def verticesInRangeSpec (n : Nat) (tour : List Nat) : Prop :=
  ∀ vertex, vertex ∈ tour → vertex < n

theorem allVerticesInRange_correct (n : Nat) (tour : List Nat) :
    allVerticesInRange n tour = true ↔ verticesInRangeSpec n tour := by
  simp [allVerticesInRange, verticesInRangeSpec]

/-- The certificate names every city 0 through n-1 at least once. -/
def allCitiesAppear (n : Nat) (tour : List Nat) : Bool :=
  (List.range n).all (fun city => tour.contains city)

def allCitiesAppearSpec (n : Nat) (tour : List Nat) : Prop :=
  ∀ city, city < n → city ∈ tour

theorem allCitiesAppear_correct (n : Nat) (tour : List Nat) :
    allCitiesAppear n tour = true ↔ allCitiesAppearSpec n tour := by
  induction n with
  | zero => simp [allCitiesAppear, allCitiesAppearSpec]
  | succ n _ =>
      simp [allCitiesAppear, allCitiesAppearSpec, List.range_succ,
        Nat.lt_succ_iff_lt_or_eq]
      constructor
      · rintro ⟨below, atN⟩ city (cityBelow | cityIsN)
        · exact below city cityBelow
        · simpa [cityIsN] using atN
      · intro all
        constructor
        · intro city cityBelow
          exact all city (Or.inl cityBelow)
        · exact all n (Or.inr rfl)

/-- Sum the directed edges in a path. -/
def pathCost (weight : Nat → Nat → Nat) : List Nat → Nat
  | [] => 0
  | [_] => 0
  | source :: target :: rest =>
      weight source target + pathCost weight (target :: rest)

/-- Sum path edges and the closing edge; a one-city tour costs zero. -/
def cycleCost (weight : Nat → Nat → Nat) : List Nat → Nat
  | [] => 0
  | [_] => 0
  | first :: second :: rest =>
      weight first second + cycleCostFrom weight first (second :: rest)
where
  cycleCostFrom (weight : Nat → Nat → Nat) (first : Nat) : List Nat → Nat
    | [] => 0
    | [last] => weight last first
    | source :: target :: rest =>
        weight source target + cycleCostFrom weight first (target :: rest)

/-- The verifier checks size, distinct cities, coverage, range, and cost. -/
def verifyTourCertificate (n : Nat) (weight : Nat → Nat → Nat)
    (bound : Nat) (tour : List Nat) : Bool :=
  decide (tour.length = n) &&
    noDuplicateVertices tour &&
    allVerticesInRange n tour &&
    allCitiesAppear n tour &&
    decide (cycleCost weight tour ≤ bound)

def validTourCertificate (n : Nat) (weight : Nat → Nat → Nat)
    (bound : Nat) (tour : List Nat) : Prop :=
  tour.length = n ∧
    uniqueTour tour ∧
    verticesInRangeSpec n tour ∧
    allCitiesAppearSpec n tour ∧
    cycleCost weight tour ≤ bound

theorem verifyTourCertificate_correct (n : Nat)
    (weight : Nat → Nat → Nat) (bound : Nat) (tour : List Nat) :
    verifyTourCertificate n weight bound tour = true ↔
      validTourCertificate n weight bound tour := by
  simp [verifyTourCertificate, validTourCertificate,
    noDuplicateVertices_correct, allVerticesInRange_correct,
    allCitiesAppear_correct, and_assoc]

/-- Decision TSP asks if at least one checked certificate exists. -/
def decisionTsp (n : Nat) (weight : Nat → Nat → Nat) (bound : Nat) : Prop :=
  ∃ tour : List Nat, validTourCertificate n weight bound tour
