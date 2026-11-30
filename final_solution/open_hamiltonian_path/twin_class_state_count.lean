import Std

/-!
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

Count-vector table sizes for a Hamiltonian-path DP that merges interchangeable
vertices into twin classes. The proof gives the exact number of possible count
vectors. It does not claim that every vector is reached on every graph; the
external Rust probe checks exponentially many reachable states on one family.
-/
namespace HamiltonianPathTwinClasses

def countVectors : List Nat → List (List Nat)
  | [] => [[]]
  | size :: rest => (List.range (size + 1)).flatMap fun count =>
      (countVectors rest).map (count :: ·)

def domainProduct : List Nat → Nat
  | [] => 1
  | size :: rest => (size + 1) * domainProduct rest

def stateCount (sizes : List Nat) : Nat := (countVectors sizes).length

def endpointStateSlots (sizes : List Nat) : Nat := sizes.length * stateCount sizes

theorem sum_map_constant {α : Type} (values : List α) (c : Nat) :
    (values.map fun _ => c).sum = values.length * c := by
  induction values with
  | nil => simp
  | cons head tail ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem count_vectors_exact (sizes : List Nat) :
    stateCount sizes = domainProduct sizes := by
  induction sizes with
  | nil => rfl
  | cons size rest ih =>
      change (countVectors rest).length = domainProduct rest at ih
      simp only [stateCount, countVectors, List.length_flatMap, List.length_map]
      rw [sum_map_constant, List.length_range, ih]
      simp [domainProduct]

theorem singleton_classes_have_exponential_count_vectors (n : Nat) :
    stateCount (List.replicate n 1) = 2 ^ n := by
  rw [count_vectors_exact]
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.replicate_succ, domainProduct]
      rw [ih, Nat.pow_succ]
      simp [Nat.mul_comm]

theorem endpoint_slots_exact (sizes : List Nat) :
    endpointStateSlots sizes = sizes.length * domainProduct sizes := by
  unfold endpointStateSlots
  rw [count_vectors_exact]

#print axioms count_vectors_exact
#print axioms singleton_classes_have_exponential_count_vectors
#print axioms endpoint_slots_exact

end HamiltonianPathTwinClasses
