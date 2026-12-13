/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Digits.Defs

/-!
# Palomar Challenge: Sharp 2k Bound for Binary Popcount-<= 3 Sum Cliques in [0, 2^k)

Standalone Palomar Comparator specification (`comparator.json`) for
`AdditivePopcountKleitman`. Exposes two tactic-free public definitions
(`binWeight`, `IsPop3SumClique`) and all 9 compared theorem statements
(the sharp `|S| ≤ 2k` bound for `k ≥ 4`, universal sharpness family,
`k = 3` threshold sharpness, `k = 4` carry-cancellation extremizer,
`k = 4` base case, coupled unshifted and shifted popcount-`≤ 2`
bipartite bounds, popcount-`≤ 2` clique bound, and shifted popcount-`≤ 3`
clique bound) with `sorry` proofs; `Solution.lean` re-exports the
complete pure-kernel proofs from `AdditivePopcountKleitman`.
Generated and checked by AI systems.
-/

@[expose] public section

namespace AdditivePopcountKleitman

/-- Binary Hamming weight (popcount / sum of base-2 digits) of a natural number `n`. -/
def binWeight (n : ℕ) : ℕ :=
  (Nat.digits 2 n).sum

/-- A finite set `S ⊆ ℕ` is a popcount-`≤ 3` sum clique if every distinct pair `a, b ∈ S`
satisfies `binWeight (a + b) ≤ 3`. -/
def IsPop3SumClique (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → binWeight (a + b) ≤ 3

/-- Main theorem: every popcount-`≤ 3` sum clique in `[0, 2^k)` (`k ≥ 4`) has size `≤ 2k`. -/
theorem additive_popcount_three_kleitman (k : ℕ) (hk : 4 ≤ k)
    (S : Finset ℕ) (hbound : ∀ x ∈ S, x < 2 ^ k)
    (hclq : IsPop3SumClique S) :
    S.card ≤ 2 * k := by
  sorry

/-- Universal sharpness: for every `k ≥ 4`, there exists a popcount-`≤ 3` sum clique
in `[0, 2^k)` of exact cardinality `2k`. -/
theorem sharpness_family (k : ℕ) (hk : 4 ≤ k) :
    ∃ S : Finset ℕ, (∀ x ∈ S, x < 2 ^ k) ∧ IsPop3SumClique S ∧ S.card = 2 * k := by
  sorry

/-- Threshold sharpness at `k = 3`: this compared existential statement asserts
existence of an `8`-element popcount-`≤ 3` sum clique `S ⊆ [0, 2^3)` (which is
uniquely `{0, 1, ..., 7}`, constructed internally from `Finset.range 8` in the
proof), showing `8 > 2 · 3`. -/
theorem cutoff_k3_exceeds_six :
    ∃ S : Finset ℕ, (∀ x ∈ S, x < 2 ^ 3) ∧ IsPop3SumClique S ∧ S.card = 8 := by
  sorry

/-- Carry non-triviality at `k = 4`: there is an `8`-element popcount-`≤ 3` sum clique
in `[0, 2^4)` containing an element of binary weight `3`. -/
theorem carry_extremizer_k4 :
    ∃ S : Finset ℕ, (∀ x ∈ S, x < 2 ^ 4) ∧ IsPop3SumClique S ∧ S.card = 8 ∧
      ∃ x ∈ S, binWeight x = 3 := by
  sorry

/-- Base case `k = 4`: any popcount-`≤ 3` sum clique in `[0, 2^4)` has size at most `8`. -/
theorem pop3_clique_card_le_eight_of_lt_sixteen (S : Finset ℕ)
    (hbound : ∀ x ∈ S, x < 2 ^ 4) (hclq : IsPop3SumClique S) :
    S.card ≤ 8 := by
  sorry

/-- Unshifted popcount-`≤ 2` bipartite cross-sum bound on `[0, 2^m)` (`m ≥ 3`). -/
theorem pop2_biclique_card_le (m : ℕ) (hm : 3 ≤ m) (E O : Finset ℕ)
    (hE : ∀ x ∈ E, x < 2 ^ m) (hO : ∀ y ∈ O, y < 2 ^ m)
    (hE2 : 2 ≤ E.card) (hO2 : 2 ≤ O.card)
    (hcross : ∀ x ∈ E, ∀ y ∈ O, binWeight (x + y) ≤ 2) :
    E.card + O.card ≤ 2 * m + 2 := by
  sorry

/-- Shifted popcount-`≤ 2` bipartite cross-sum bound on `[0, 2^m)` (`m ≥ 3`). -/
theorem pop2_shifted_biclique_card_le (m : ℕ) (hm : 3 ≤ m) (E O : Finset ℕ)
    (hE : ∀ x ∈ E, x < 2 ^ m) (hO : ∀ y ∈ O, y < 2 ^ m)
    (hE2 : 2 ≤ E.card) (hO2 : 2 ≤ O.card)
    (hcross : ∀ x ∈ E, ∀ y ∈ O, binWeight (x + y + 1) ≤ 2) :
    E.card + O.card ≤ 2 * m + 2 := by
  sorry

/-- Popcount-`≤ 2` sum cliques in `[0, 2^k)` (`k ≥ 3`) have size at most `k + 1`. -/
theorem pop2_clique_card_le (k : ℕ) (hk : 3 ≤ k) (S : Finset ℕ)
    (hS : ∀ x ∈ S, x < 2 ^ k)
    (h : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → binWeight (a + b) ≤ 2) :
    S.card ≤ k + 1 := by
  sorry

/-- Shifted popcount-`≤ 3` sum cliques in `[0, 2^m)` (`m ≥ 4`) have size at most `m + 4`. -/
theorem shifted_pop3_clique_card_le (m : ℕ) (hm : 4 ≤ m) (O : Finset ℕ)
    (hbound : ∀ y ∈ O, y < 2 ^ m)
    (hclq : ∀ a ∈ O, ∀ b ∈ O, a ≠ b → binWeight (a + b + 1) ≤ 3) :
    O.card ≤ m + 4 := by
  sorry

end AdditivePopcountKleitman
