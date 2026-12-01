-- SPDX-License-Identifier: AGPL-3.0-only
-- Copyright (C) 2026 Adi (Noor Tauqir)
import Std

/-!
Finite core for a local nonlinear isolation row. The formula-picked mask is
the AND of two variables from a clause. This file checks every Boolean mask
on two bits against every pair of distinct inputs and all affine seeds. It
checks truth-table CNF size, exact AND/XOR Tseitin clauses, and unique
extensions for arbitrary XOR chains. There is no SAT contractor here.
-/

namespace LocalNonlinearIsolation

def xor (a b : Bool) : Bool := Bool.xor a b

def affineTwo (assignment seed : Nat) : Bool :=
  xor (Nat.testBit seed 2)
    (xor (Nat.testBit seed 0 && Nat.testBit assignment 0)
      (Nat.testBit seed 1 && Nat.testBit assignment 1))

/-- An arbitrary two-bit truth table; AND is one table in this family. -/
def localMask (table assignment : Nat) : Bool :=
  Nat.testBit table assignment

def maskedHash (table assignment seed : Nat) : Bool :=
  xor (affineTwo assignment seed) (localMask table assignment)

def pairCode (table left right seed : Nat) : Nat :=
  (if maskedHash table left seed then 2 else 0) +
    (if maskedHash table right seed then 1 else 0)

def pairCount (table left right output : Nat) : Nat :=
  ((List.range 8).filter
    (fun seed => pairCode table left right seed == output)).length

/-- Every fixed two-bit mask preserves pairwise uniform outputs. -/
theorem two_bit_local_mask_hash_is_pairwise_uniform :
    ∀ table : Fin 16, ∀ left right output : Fin 4,
      left.val ≠ right.val →
      pairCount table.val left.val right.val output.val = 2 := by
  decide

def twoRowPairCount
    (leftTable rightTable left right leftOutput rightOutput : Nat) : Nat :=
  pairCount leftTable left right leftOutput *
    pairCount rightTable left right rightOutput

/-- Independent row seeds remain uniform with row-specific fixed local masks. -/
theorem two_rows_with_row_specific_masks_are_pairwise_uniform :
    ∀ leftTable rightTable : Fin 16, ∀ left right : Fin 4,
      left.val ≠ right.val → ∀ leftOutput rightOutput : Fin 4,
        twoRowPairCount leftTable.val rightTable.val left.val right.val
          leftOutput.val rightOutput.val = 4 := by
  intro leftTable rightTable left right hDistinct leftOutput rightOutput
  have hLeft := two_bit_local_mask_hash_is_pairwise_uniform
    leftTable left right leftOutput hDistinct
  have hRight := two_bit_local_mask_hash_is_pairwise_uniform
    rightTable left right rightOutput hDistinct
  simp [twoRowPairCount, hLeft, hRight]

/-- A constant row keeps exactly the inputs with the chosen mask bit. -/
theorem constant_row_keeps_mask_value :
    ∀ table assignment : Nat, ∀ constant : Bool,
      xor constant (localMask table assignment) = false ↔
        localMask table assignment = constant := by
  intro table assignment constant
  cases constant <;> cases h : localMask table assignment <;>
    simp [xor]

def andGateCnf (left right output : Bool) : Bool :=
  ((!left || !right || output) && (left || !output) && (right || !output))

def xorGateCnf (left right output : Bool) : Bool :=
  ((left || right || !output) && (!left || !right || !output) &&
    (left || !right || output) && (!left || right || output))

theorem and_gate_cnf_is_exact :
    ∀ left right output : Bool,
      andGateCnf left right output = true ↔ output = (left && right) := by
  decide

theorem xor_gate_cnf_is_exact :
    ∀ left right output : Bool,
      xorGateCnf left right output = true ↔ output = xor left right := by
  decide

def xorChainCnf (initial : Bool) (terms outputs : List Bool) : Bool :=
  match terms, outputs with
  | [], [] => true
  | term :: terms, output :: outputs =>
      xorGateCnf initial term output && xorChainCnf output terms outputs
  | _, _ => false

def xorChainValues (initial : Bool) : List Bool → List Bool
  | [] => []
  | term :: terms =>
      let next := xor initial term
      next :: xorChainValues next terms

/-- A gate chain is satisfiable exactly by its computed intermediate values. -/
theorem xor_chain_cnf_iff_values (initial : Bool) (terms outputs : List Bool) :
    xorChainCnf initial terms outputs = true ↔
      outputs = xorChainValues initial terms := by
  induction terms generalizing initial outputs with
  | nil =>
      cases outputs <;> simp [xorChainCnf, xorChainValues]
  | cons term terms ih =>
      cases outputs with
      | nil => simp [xorChainCnf, xorChainValues]
      | cons output outputs =>
          change (xorGateCnf initial term output &&
            xorChainCnf output terms outputs) = true ↔
            output :: outputs = xorChainValues initial (term :: terms)
          simp only [Bool.and_eq_true, xor_gate_cnf_is_exact, ih]
          by_cases h : output = xor initial term <;>
            simp [xorChainValues, h]

/-- Every fixed-input XOR chain has one auxiliary assignment. -/
theorem xor_chain_exists_unique_extension (initial : Bool) (terms : List Bool) :
    ∃ outputs : List Bool,
      xorChainCnf initial terms outputs = true ∧
        ∀ other, xorChainCnf initial terms other = true → other = outputs := by
  refine ⟨xorChainValues initial terms, ?_, ?_⟩
  · exact (xor_chain_cnf_iff_values initial terms _).mpr rfl
  · intro other h
    exact (xor_chain_cnf_iff_values initial terms other).mp h

def xorFold (initial : Bool) : List Bool → Bool
  | [] => initial
  | term :: terms => xorFold (xor initial term) terms

def nonlinearRowSemantics (left right constant product : Bool)
    (terms outputs : List Bool) : Prop :=
  andGateCnf left right product = true ∧
    xorChainCnf product terms outputs = true ∧
      xorFold product terms = constant

/-- The AND gate, XOR chain, and final row check have exact semantics. -/
theorem nonlinear_row_semantics_iff (left right constant product : Bool)
    (terms outputs : List Bool) :
    nonlinearRowSemantics left right constant product terms outputs ↔
      product = (left && right) ∧
        outputs = xorChainValues product terms ∧
        xorFold product terms = constant := by
  simp [nonlinearRowSemantics, and_gate_cnf_is_exact, xor_chain_cnf_iff_values]

/-- Every kept row has its computed gate values, and no other gate values. -/
theorem nonlinear_row_has_unique_auxiliaries
    (left right constant : Bool) (terms : List Bool)
    (hKeep : xorFold (left && right) terms = constant) :
    ∃ product outputs,
      nonlinearRowSemantics left right constant product terms outputs ∧
        ∀ otherProduct otherOutputs,
          nonlinearRowSemantics left right constant otherProduct terms otherOutputs →
            otherProduct = product ∧ otherOutputs = outputs := by
  refine ⟨left && right, xorChainValues (left && right) terms, ?_, ?_⟩
  · rw [nonlinear_row_semantics_iff]
    exact ⟨rfl, rfl, hKeep⟩
  · intro otherProduct otherOutputs h
    rw [nonlinear_row_semantics_iff] at h
    exact ⟨h.1, by simpa [h.1] using h.2.1⟩

def boundedModuloWidth (k : Nat) : Nat :=
  if k ≤ 1 then 0 else Nat.log2 (k - 1) + 1

/-- The fixed bit width is enough for every residue, but is less than 2k. -/
theorem bounded_modulo_width_bounds (k : Nat) (hk : 0 < k) :
    k ≤ 2 ^ boundedModuloWidth k ∧ 2 ^ boundedModuloWidth k < 2 * k := by
  by_cases hOne : k ≤ 1
  · have hkLower : 1 ≤ k := (Nat.succ_le_iff).mpr hk
    have hEq : k = 1 := Nat.le_antisymm hOne hkLower
    subst k
    decide
  · have hTwo : 1 < k := Nat.not_le.mp hOne
    have hkSub : 0 < k - 1 := (Nat.sub_pos_iff_lt).2 hTwo
    have hLower := @Nat.lt_log2_self (k - 1)
    have hPowLower : k ≤ 2 ^ (Nat.log2 (k - 1) + 1) := by
      have hSucc : (k - 1).succ ≤ 2 ^ (Nat.log2 (k - 1) + 1) :=
        Nat.succ_le_iff.mpr hLower
      have hSub : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.le_of_lt hTwo)
      simpa [hSub] using hSucc
    have hSubNe : k - 1 ≠ 0 := Nat.ne_of_gt hkSub
    have hLog : 2 ^ Nat.log2 (k - 1) ≤ k - 1 := by
      exact (Nat.le_log2 hSubNe).mp (Nat.le_refl _)
    have hPowUpper : 2 ^ (Nat.log2 (k - 1) + 1) < 2 * k := by
      rw [Nat.pow_succ]
      calc
        2 ^ Nat.log2 (k - 1) * 2 ≤ (k - 1) * 2 := Nat.mul_le_mul_right 2 hLog
        _ < ((k - 1) + 1) * 2 :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self (k - 1)) (by decide)
        _ = 2 * k := by rw [Nat.sub_add_cancel (Nat.le_of_lt hTwo), Nat.mul_comm]
    simpa [boundedModuloWidth, hOne] using And.intro hPowLower hPowUpper

def boundedModuloPreimages (k w residue : Nat) : List Nat :=
  (List.range (2 ^ w)).filter (fun seed => seed % k == residue)

theorem bounded_modulo_residue_has_seed (k w : Nat)
    (hkw : k ≤ 2 ^ w) (residue : Fin k) :
    ∃ seed, seed ∈ List.range (2 ^ w) ∧ seed % k = residue.val := by
  refine ⟨residue.val, ?_, ?_⟩
  · exact List.mem_range.mpr (Nat.lt_of_lt_of_le residue.isLt hkw)
  · exact Nat.mod_eq_of_lt residue.isLt

theorem bounded_modulo_preimage_count_positive (k w : Nat)
    (hkw : k ≤ 2 ^ w) (residue : Fin k) :
    0 < (boundedModuloPreimages k w residue.val).length := by
  have hseed := bounded_modulo_residue_has_seed k w hkw residue
  rcases hseed with ⟨seed, hRange, hMod⟩
  have hmem : seed ∈ boundedModuloPreimages k w residue.val := by
    simp [boundedModuloPreimages, hRange, hMod]
  exact (List.length_pos_iff).2 (List.ne_nil_of_mem hmem)

/-- Cross-multiplied form: each residue has probability greater than 1/(2k). -/
theorem bounded_modulo_probability_bound (k : Nat) (hk : 0 < k)
    (residue : Fin k) :
    2 ^ boundedModuloWidth k <
      2 * k * (boundedModuloPreimages k (boundedModuloWidth k) residue.val).length := by
  have hWidth := bounded_modulo_width_bounds k hk
  have hCount :=
    bounded_modulo_preimage_count_positive k (boundedModuloWidth k) hWidth.1 residue
  have hScale : 2 * k ≤
      2 * k * (boundedModuloPreimages k (boundedModuloWidth k) residue.val).length :=
    Nat.le_mul_of_pos_right
      (m := (boundedModuloPreimages k (boundedModuloWidth k) residue.val).length)
      (2 * k) hCount
  exact Nat.lt_of_lt_of_le hWidth.2 hScale

def twoInputRowKeeps (x0 x1 a0 a1 constant : Bool) : Bool :=
  !(xor constant (xor (xor (a0 && x0) (a1 && x1)) (x0 && x1)))

def twoInputRowCircuit
    (x0 x1 a0 a1 constant : Bool) (aux : Nat) : Bool :=
  let product := Nat.testBit aux 0
  let mid := Nat.testBit aux 1
  let result := Nat.testBit aux 2
  andGateCnf x0 x1 product &&
    xorGateCnf product (a0 && x0) mid &&
    xorGateCnf mid (a1 && x1) result &&
    (result == constant)

def twoInputRowExtensionCount
    (x0 x1 a0 a1 constant : Bool) : Nat :=
  ((List.range 8).filter
    (fun aux => twoInputRowCircuit x0 x1 a0 a1 constant aux)).length

/-- The Tseitin encoding has one auxiliary extension exactly when the row keeps x. -/
theorem two_input_row_tseitin_is_parsimonious :
    ∀ x0 x1 a0 a1 constant : Bool,
      twoInputRowExtensionCount x0 x1 a0 a1 constant =
        if twoInputRowKeeps x0 x1 a0 a1 constant then 1 else 0 := by
  intro x0 x1 a0 a1 constant
  cases x0 <;> cases x1 <;> cases a0 <;> cases a1 <;> cases constant <;>
    decide

def forbiddenRowCount (table width : Nat) : Nat :=
  ((List.range (2 ^ width)).filter
    (fun assignment => !(Nat.testBit table assignment))).length

theorem forbidden_row_count_bound (table width : Nat) :
    forbiddenRowCount table width ≤ 2 ^ width := by
  unfold forbiddenRowCount
  have h := List.length_filter_le
    (fun assignment => !(Nat.testBit table assignment)) (List.range (2 ^ width))
  simpa using h

def forbiddenLiteralCount (table width : Nat) : Nat :=
  width * forbiddenRowCount table width

theorem forbidden_literal_count_bound (table width : Nat) :
    forbiddenLiteralCount table width ≤ width * 2 ^ width := by
  unfold forbiddenLiteralCount
  exact Nat.mul_le_mul_left width (forbidden_row_count_bound table width)

/-- The added row selects a subset of the original satisfying assignments. -/
def models (width : Nat) (formula : Nat → Bool) : List Nat :=
  (List.range (2 ^ width)).filter formula

theorem adding_a_row_cannot_add_models (width : Nat)
    (formula row : Nat → Bool) :
    (models width (fun x => formula x && row x)).length ≤
      (models width formula).length := by
  unfold models
  have h := List.length_filter_le row ((List.range (2 ^ width)).filter formula)
  have eq : (List.range (2 ^ width)).filter (fun x => formula x && row x) =
      ((List.range (2 ^ width)).filter formula).filter row := by
    simp [List.filter_filter, Bool.and_comm]
  rw [eq]
  exact h

theorem rows_preserve_zero_or_one_promise (width : Nat)
    (formula row : Nat → Bool)
    (h : (models width formula).length ≤ 1) :
    (models width (fun x => formula x && row x)).length ≤ 1 := by
  exact Nat.le_trans (adding_a_row_cannot_add_models width formula row) h

#print axioms two_bit_local_mask_hash_is_pairwise_uniform
#print axioms two_rows_with_row_specific_masks_are_pairwise_uniform
#print axioms constant_row_keeps_mask_value
#print axioms and_gate_cnf_is_exact
#print axioms xor_gate_cnf_is_exact
#print axioms xor_chain_cnf_iff_values
#print axioms xor_chain_exists_unique_extension
#print axioms nonlinear_row_semantics_iff
#print axioms nonlinear_row_has_unique_auxiliaries
#print axioms bounded_modulo_width_bounds
#print axioms bounded_modulo_probability_bound
#print axioms two_input_row_tseitin_is_parsimonious
#print axioms forbidden_row_count_bound
#print axioms forbidden_literal_count_bound
#print axioms adding_a_row_cannot_add_models
#print axioms rows_preserve_zero_or_one_promise

end LocalNonlinearIsolation
