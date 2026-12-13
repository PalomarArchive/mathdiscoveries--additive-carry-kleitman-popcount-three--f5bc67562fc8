/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Digits.Defs

/-!
# Public Definitions (`AdditivePopcountKleitman.Defs`)

Tactic-free public definitions matching `Challenge.lean` verbatim:
- `binWeight`: binary Hamming weight (sum of base-2 digits of `n : ℕ`).
- `IsPop3SumClique`: pairwise `binWeight (a + b) ≤ 3` on distinct elements of `S : Finset ℕ`.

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

end AdditivePopcountKleitman
