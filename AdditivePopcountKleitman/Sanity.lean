/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AdditivePopcountKleitman

import Mathlib.Tactic

/-!
# Kernel-Checked Hypothesis-Satisfiability Witnesses and Definition Tests (`AdditivePopcountKleitman.Sanity`)

Provides:
1. Affirmative and negative tests for both public definitions in `Challenge.lean`
   (`binWeight`, `IsPop3SumClique`);
2. Constructive hypothesis-satisfiability witnesses (`∃ ..., True`) for every binder-bearing compared
   theorem in `Challenge.lean` (all 7 binder-bearing theorems of the 9 compared theorems;
   `cutoff_k3_exceeds_six` and `carry_extremizer_k4` are zero-leading-binder closed propositions).

Zero `sorry`, zero `native_decide`, standard axioms only.
Generated and checked by AI systems.
-/

@[expose] public section

namespace AdditivePopcountKleitman.Sanity

open AdditivePopcountKleitman

/-! ## 1. Affirmative & Negative Definition Tests (All 2 Public Definitions) -/

-- 1. binWeight
theorem binWeight_pos : binWeight 7 = 3 := by decide

theorem binWeight_neg : binWeight 7 ≠ 2 := by decide

-- 2. IsPop3SumClique
theorem isPop3SumClique_pos : IsPop3SumClique ({0, 1, 2} : Finset ℕ) := by
  intro a ha b hb hab
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  all_goals first | exact absurd rfl hab | decide

theorem isPop3SumClique_neg : ¬ IsPop3SumClique ({0, 15} : Finset ℕ) := by
  intro h
  have h15 : binWeight (0 + 15) ≤ 3 :=
    h 0 (by simp) 15 (by simp) (by omega)
  exact absurd h15 (by decide)

/-! ## 2. Hypothesis-Satisfiability Witnesses for All 7 Binder-Bearing Compared Theorems -/

-- [C01] additive_popcount_three_kleitman
theorem additive_popcount_three_kleitman_nonvacuous :
    ∃ (k : ℕ) (_ : 4 ≤ k) (S : Finset ℕ) (_ : ∀ x ∈ S, x < 2 ^ k)
      (_ : IsPop3SumClique S), True :=
  ⟨4, le_rfl, {0, 1, 2}, by decide, isPop3SumClique_pos, trivial⟩

-- [C02] sharpness_family
theorem sharpness_family_nonvacuous :
    ∃ (k : ℕ) (_ : 4 ≤ k), True :=
  ⟨4, le_rfl, trivial⟩

-- [C05] pop3_clique_card_le_eight_of_lt_sixteen
theorem pop3_clique_card_le_eight_of_lt_sixteen_nonvacuous :
    ∃ (S : Finset ℕ) (_ : ∀ x ∈ S, x < 2 ^ 4) (_ : IsPop3SumClique S), True :=
  ⟨{0, 1, 2}, by decide, isPop3SumClique_pos, trivial⟩

-- [C06] pop2_biclique_card_le
theorem pop2_biclique_card_le_nonvacuous :
    ∃ (m : ℕ) (_ : 3 ≤ m) (E O : Finset ℕ)
      (_ : ∀ x ∈ E, x < 2 ^ m) (_ : ∀ y ∈ O, y < 2 ^ m)
      (_ : 2 ≤ E.card) (_ : 2 ≤ O.card)
      (_ : ∀ x ∈ E, ∀ y ∈ O, binWeight (x + y) ≤ 2), True := by
  refine ⟨3, le_rfl, {0, 1}, {0, 1}, by decide, by decide, by decide, by decide, ?_, trivial⟩
  intro x hx y hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

-- [C07] pop2_shifted_biclique_card_le
theorem pop2_shifted_biclique_card_le_nonvacuous :
    ∃ (m : ℕ) (_ : 3 ≤ m) (E O : Finset ℕ)
      (_ : ∀ x ∈ E, x < 2 ^ m) (_ : ∀ y ∈ O, y < 2 ^ m)
      (_ : 2 ≤ E.card) (_ : 2 ≤ O.card)
      (_ : ∀ x ∈ E, ∀ y ∈ O, binWeight (x + y + 1) ≤ 2), True := by
  refine ⟨3, le_rfl, {0, 1}, {0, 1}, by decide, by decide, by decide, by decide, ?_, trivial⟩
  intro x hx y hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

-- [C08] pop2_clique_card_le
theorem pop2_clique_card_le_nonvacuous :
    ∃ (k : ℕ) (_ : 3 ≤ k) (S : Finset ℕ) (_ : ∀ x ∈ S, x < 2 ^ k)
      (_ : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → binWeight (a + b) ≤ 2), True := by
  refine ⟨3, le_rfl, {0, 1}, by decide, ?_, trivial⟩
  intro a ha b hb hab
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  all_goals first | exact absurd rfl hab | decide

-- [C09] shifted_pop3_clique_card_le
theorem shifted_pop3_clique_card_le_nonvacuous :
    ∃ (m : ℕ) (_ : 4 ≤ m) (O : Finset ℕ) (_ : ∀ y ∈ O, y < 2 ^ m)
      (_ : ∀ a ∈ O, ∀ b ∈ O, a ≠ b → binWeight (a + b + 1) ≤ 3), True := by
  refine ⟨4, le_rfl, {0, 1}, by decide, ?_, trivial⟩
  intro a ha b hb hab
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  all_goals first | exact absurd rfl hab | decide

end AdditivePopcountKleitman.Sanity
