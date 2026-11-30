/-
Copyright (C) 2026 Adi (Noor Tauqir)
Licensed under the GNU Affero General Public License, version 3.

One pentagon has no three-vertex clique. The joined-family search attack
uses this fact component by component; this file checks the local claim.
-/

import Lean

def c5Edge (a b : Fin 5) : Prop :=
  b.val = (a.val + 1) % 5 ∨ a.val = (b.val + 1) % 5

theorem c5_triangle_free :
    ∀ a b c : Fin 5, a ≠ b → b ≠ c → c ≠ a →
      c5Edge a b → c5Edge b c → c5Edge c a → False := by
  unfold c5Edge
  decide

def C5Clique (vs : List (Fin 5)) : Prop :=
  vs.Nodup ∧ ∀ a ∈ vs, ∀ b ∈ vs, a ≠ b → c5Edge a b

theorem c5_clique_length_le_two (vs : List (Fin 5)) (h : C5Clique vs) :
    vs.length ≤ 2 := by
  by_cases hlen : vs.length ≤ 2
  · exact hlen
  · have h3 : 3 ≤ vs.length := by omega
    cases vs with
    | nil => simp at h3
    | cons a rest =>
      cases rest with
      | nil => simp at h3
      | cons b rest2 =>
        cases rest2 with
        | nil => simp at h3
        | cons c rest3 =>
          have ha_not_tail : a ∉ b :: c :: rest3 :=
            (List.nodup_cons.mp h.1).1
          have hab : a ≠ b := by
            intro heq
            subst b
            exact ha_not_tail (by simp)
          have hca : c ≠ a := by
            intro heq
            subst a
            exact ha_not_tail (by simp)
          have hb_not_tail : b ∉ c :: rest3 :=
            (List.nodup_cons.mp (List.nodup_cons.mp h.1).2).1
          have hbc : b ≠ c := by
            intro heq
            subst c
            exact hb_not_tail (by simp)
          have habE : c5Edge a b := h.2 a (by simp) b (by simp) hab
          have hbcE : c5Edge b c := h.2 b (by simp) c (by simp) hbc
          have hcaE : c5Edge c a := h.2 c (by simp) a (by simp) hca
          exact False.elim (c5_triangle_free a b c hab hbc hca habE hbcE hcaE)

#print axioms c5_clique_length_le_two
