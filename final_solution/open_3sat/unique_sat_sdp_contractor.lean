-- SPDX-License-Identifier: AGPL-3.0-only
-- Copyright (C) 2026 Adi (Noor Tauqir)
import Std

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-!
An exact degree-4 moment certificate for the odd-charge Petersen Tseitin
3-CNF used by `FlintPetersenTseitin`.

The variables are spins in {-1,+1}.  `momentTable` gives the truncated
pseudoexpectation on character monomials. `basisTags` assigns each degree-at-
most-two character a class and a sign, and `gramCheck` checks every entry of
the 121-by-121 moment matrix against the resulting one-hot Gram factorization.
`allClauseLocalizersZero` checks E[q_C z_T]=0 for all 40 clauses and every
multiplier character z_T of degree at most one. The common denominator 8 of
the clause indicators was cleared in `localizerNumerator`.

The final finite checks record a valid nonlinear-filter row embedding: a
forced-zero input bit and a forced-zero AND output make each selected row
redundant. The report explains the exact seed and its scope.
-/

namespace UniqueSatSdpContractor

abbrev Tag := Nat × (Nat × Int)

def momentTable : List (Nat × Int) :=
  [ (0, 1), (49, -1), (67, 1), (114, -1), (134, 1), (197, 1)
  , (268, 1), (394, 1), (536, 1), (553, -1), (788, 1), (3078, 1)
  , (3200, 1), (5760, 1), (6168, 1), (6656, 1), (9504, 1), (10816, 1)
  , (12291, 1), (12352, 1), (17425, -1), (17440, 1), (18592, 1)
  , (20800, 1), (24588, 1), (24832, 1) ]

def moment (mask : Nat) : Int :=
  match momentTable.find? (fun entry => entry.1 == mask) with
  | some entry => entry.2
  | none => 0

-- The 121 square-free spin characters of degree at most two.
-- The second field is (coset class, sign); it is an explicit Gram vector tag.
def basisTags : List Tag :=
  [ (0, (0, 1)), (1, (1, 1)), (2, (2, 1)), (4, (3, 1))
  , (8, (4, 1)), (16, (5, 1)), (32, (6, 1)), (64, (7, 1))
  , (128, (8, 1)), (256, (9, 1)), (512, (10, 1)), (1024, (11, 1))
  , (2048, (12, 1)), (4096, (13, 1)), (8192, (14, 1)), (16384, (15, 1))
  , (3, (7, 1)), (5, (16, 1)), (9, (17, 1)), (17, (6, -1))
  , (33, (5, -1)), (65, (2, 1)), (129, (18, 1)), (257, (19, 1))
  , (513, (20, 1)), (1025, (21, 1)), (2049, (22, 1)), (4097, (23, 1))
  , (8193, (24, 1)), (16385, (25, 1)), (6, (8, 1)), (10, (26, 1))
  , (18, (27, 1)), (34, (28, 1)), (66, (1, 1)), (130, (3, 1))
  , (258, (29, 1)), (514, (30, 1)), (1026, (31, 1)), (2050, (32, 1))
  , (4098, (24, 1)), (8194, (23, 1)), (16386, (33, 1)), (12, (9, 1))
  , (20, (34, 1)), (36, (35, 1)), (68, (18, 1)), (132, (2, 1))
  , (260, (4, 1)), (516, (36, 1)), (1028, (32, 1)), (2052, (31, 1))
  , (4100, (37, 1)), (8196, (38, 1)), (16388, (39, 1)), (24, (10, 1))
  , (40, (20, -1)), (72, (40, 1)), (136, (29, 1)), (264, (3, 1))
  , (520, (5, 1)), (1032, (41, 1)), (2056, (42, 1)), (4104, (43, 1))
  , (8200, (39, 1)), (16392, (38, 1)), (48, (1, -1)), (80, (28, -1))
  , (144, (44, 1)), (272, (36, 1)), (528, (4, 1)), (1040, (25, -1))
  , (2064, (43, 1)), (4112, (42, 1)), (8208, (45, 1)), (16400, (21, -1))
  , (96, (27, -1)), (160, (46, 1)), (288, (47, 1)), (544, (17, -1))
  , (1056, (15, 1)), (2080, (48, 1)), (4128, (49, 1)), (8224, (50, 1))
  , (16416, (11, 1)), (192, (16, 1)), (320, (51, 1)), (576, (52, 1))
  , (1088, (53, 1)), (2112, (54, 1)), (4160, (14, 1)), (8256, (13, 1))
  , (16448, (55, 1)), (384, (26, 1)), (640, (56, 1)), (1152, (12, 1))
  , (2176, (11, 1)), (4224, (57, 1)), (8320, (58, 1)), (16512, (48, 1))
  , (768, (34, 1)), (1280, (50, 1)), (2304, (59, 1)), (4352, (55, 1))
  , (8448, (15, 1)), (16640, (14, 1)), (1536, (57, 1)), (2560, (13, 1))
  , (4608, (12, 1)), (8704, (54, 1)), (16896, (60, 1)), (3072, (8, 1))
  , (5120, (56, 1)), (9216, (47, 1)), (17408, (6, 1)), (6144, (10, 1))
  , (10240, (52, 1)), (18432, (46, 1)), (12288, (7, 1)), (20480, (51, 1))
  , (24576, (9, 1)) ]

def gramVector (entry : Tag) (classId : Nat) : Int :=
  if entry.2.1 == classId then entry.2.2 else 0

-- Dot product of the signed one-hot vectors. The range check below guarantees
-- that each vector's one nonzero coordinate is among 0,...,60.
def gramDot (left right : Tag) : Int :=
  if left.2.1 == right.2.1 then left.2.2 * right.2.2 else 0

def gramCheck : Bool :=
  basisTags.all fun left =>
    basisTags.all fun right =>
      moment (Nat.xor left.1 right.1) == gramDot left right

theorem basis_has_121_characters : basisTags.length = 121 := by decide

theorem moment_table_has_26_entries : momentTable.length = 26 := by decide

theorem tags_are_unique : (basisTags.map Prod.fst).Nodup := by decide

theorem every_gram_tag_is_signed_unit :
    basisTags.all (fun entry => entry.2.2 * entry.2.2 == 1) = true := by decide

theorem every_gram_class_is_in_range :
    basisTags.all (fun entry => entry.2.1 < 61) = true := by decide

/-- Exact integer Gram certificate: M[A,B] is the dot product of the
one-hot vectors encoded by the tags. Hence the degree-4 moment matrix is PSD. -/
theorem moment_matrix_has_exact_gram_factorization : gramCheck = true := by decide

-- The edge scopes and charges are exactly those in
-- `FlintPetersenTseitin.equations`.
def scopes : List (List Nat) :=
  [ [0, 4, 5], [0, 1, 6], [1, 2, 7], [2, 3, 8], [3, 4, 9]
  , [5, 10, 14], [6, 12, 13], [7, 10, 11], [8, 13, 14], [9, 11, 12] ]

def bitAt (mask index : Nat) : Bool := Nat.land mask (2 ^ index) != 0

def localParity (assignment : Nat) : Bool :=
  (bitAt assignment 0 != bitAt assignment 1) != bitAt assignment 2

def scopeMask (vertex localSubset : Nat) : Nat :=
  let scope := scopes.getD vertex []
  (List.range 3).foldl (fun mask localIndex =>
    if bitAt localSubset localIndex then
      Nat.xor mask (2 ^ (scope.getD localIndex 0))
    else mask) 0

def spinAt (assignment index : Nat) : Int :=
  if bitAt assignment index then -1 else 1

def localCoefficient (assignment localSubset : Nat) : Int :=
  (List.range 3).foldl (fun coefficient localIndex =>
    if bitAt localSubset localIndex then
      coefficient * spinAt assignment localIndex
    else coefficient) 1

def localizerNumerator (vertex badAssignment multiplier : Nat) : Int :=
  (List.range 8).foldl (fun total localSubset =>
    total + localCoefficient badAssignment localSubset *
      moment (Nat.xor (scopeMask vertex localSubset) multiplier)) 0

def allClauseLocalizersZero : Bool :=
  (List.range 10).all fun vertex =>
    (List.range 8).all fun badAssignment =>
      if localParity badAssignment != (vertex == 0) then
        (List.range 16).all fun multiplierCode =>
          let multiplier :=
            if multiplierCode == 0 then 0 else 2 ^ (multiplierCode - 1)
          localizerNumerator vertex badAssignment multiplier == 0
      else true

/-- For each clause false-indicator q_C and each constant/linear character z_T,
the cleared numerator of E[q_C z_T] is zero. -/
theorem all_degree_four_clause_localizers_vanish : allClauseLocalizersZero = true := by decide

def paddingTautology (forcedZero extra : Bool) : Bool :=
  forcedZero || !forcedZero || extra

def rowAndClauses (left right product : Bool) : Bool :=
  (!left || !right || product) &&
    (left || !product) && (right || !product) && !product

theorem forced_zero_padding_is_satisfied :
    ∀ extra : Bool, (!false) && paddingTautology false extra = true := by decide

theorem selected_zero_mask_rows_are_satisfied :
    ∀ edgeValue : Bool, rowAndClauses edgeValue false false = true := by decide

#print axioms moment_matrix_has_exact_gram_factorization
#print axioms all_degree_four_clause_localizers_vanish
#print axioms forced_zero_padding_is_satisfied
#print axioms selected_zero_mask_rows_are_satisfied

end UniqueSatSdpContractor
