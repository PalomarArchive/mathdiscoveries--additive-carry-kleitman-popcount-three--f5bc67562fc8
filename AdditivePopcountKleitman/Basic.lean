/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AdditivePopcountKleitman.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Digits.Defs

import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Size
import Mathlib.Tactic

/-!
# Pure-Kernel Proofs for `AdditivePopcountKleitman`

Proves all 9 compared theorems declared in `Challenge.lean`:
1. `additive_popcount_three_kleitman`: sharp `|S| ≤ 2k` bound for popcount-`≤ 3` sum cliques
   in `[0, 2^k)` (`k ≥ 4`).
2. `sharpness_family`: universal `2k` construction for all `k ≥ 4`.
3. `cutoff_k3_exceeds_six`: `k = 3` threshold sharpness (`{0, ..., 7}`, size `8 > 6`).
4. `carry_extremizer_k4`: `k = 4` carry-cancellation extremizer `{0, 1, 2, 3, 4, 5, 7, 9}`.
5. `pop3_clique_card_le_eight_of_lt_sixteen`: `k = 4` pairing-involution base case (`|S| ≤ 8`).
6. `pop2_biclique_card_le`: unshifted popcount-`≤ 2` bipartite bound (`|E| + |O| ≤ 2m + 2`).
7. `pop2_shifted_biclique_card_le`: shifted popcount-`≤ 2` bipartite bound (`|E| + |O| ≤ 2m + 2`).
8. `pop2_clique_card_le`: popcount-`≤ 2` sum clique bound (`|S| ≤ k + 1`, `k ≥ 3`).
9. `shifted_pop3_clique_card_le`: shifted popcount-`≤ 3` sum clique bound (`|O| ≤ m + 4`, `m ≥ 4`).

Zero `sorry`, zero `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only.
Generated and checked by AI systems.
-/

@[expose] public section

namespace AdditivePopcountKleitman

/-! ## 1. Binary Weight Digit Identities -/

private theorem bw_zero : binWeight 0 = 0 := by
  simp [binWeight]

private theorem bw_two_mul (n : ℕ) : binWeight (2 * n) = binWeight n := by
  rcases n with _ | n
  · simp [binWeight]
  · unfold binWeight
    rw [Nat.digits_def' (by omega : 2 ≤ 2) (by omega : 0 < 2 * (n + 1))]
    have hmod : 2 * (n + 1) % 2 = 0 := by omega
    have hdiv : 2 * (n + 1) / 2 = n + 1 := by omega
    simp [hmod, hdiv]

private theorem bw_two_mul_add_one (n : ℕ) :
    binWeight (2 * n + 1) = binWeight n + 1 := by
  unfold binWeight
  rw [Nat.digits_def' (by omega : 2 ≤ 2) (by omega : 0 < 2 * n + 1)]
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [hmod, hdiv]
  simp [Nat.add_comm]

private theorem bw_eq_half_add_mod (n : ℕ) : binWeight n = binWeight (n / 2) + n % 2 := by
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have hx : n = 2 * (n / 2) := by omega
    conv_lhs => rw [hx]
    rw [bw_two_mul, h, Nat.add_zero]
  · have hx : n = 2 * (n / 2) + 1 := by omega
    conv_lhs => rw [hx]
    rw [bw_two_mul_add_one, h]

private theorem bw_succ_le (n : ℕ) : binWeight (n + 1) ≤ binWeight n + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h1 : m + m = 2 * m := by omega
      rw [h1, bw_two_mul_add_one, bw_two_mul]
    · have h1 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
      rw [h1, bw_two_mul, bw_two_mul_add_one]
      have hm : m < 2 * m + 1 := by omega
      have hih := ih m hm
      omega

private theorem bw_add_le (a b : ℕ) :
    binWeight (a + b) ≤ binWeight a + binWeight b := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [bw_zero]
    · have hdiv : a / 2 < a := Nat.div_lt_self ha (by omega)
      have hrm : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hbm : b % 2 = 0 ∨ b % 2 = 1 := by omega
      rcases hrm with ha0 | ha1 <;> rcases hbm with hb0 | hb1
      · have hsum : a + b = 2 * (a / 2 + b / 2) := by omega
        have ha' : a = 2 * (a / 2) := by omega
        have hb' : b = 2 * (b / 2) := by omega
        have hwa : binWeight a = binWeight (a / 2) := by
          conv_lhs => rw [ha']
          exact bw_two_mul (a / 2)
        have hwb : binWeight b = binWeight (b / 2) := by
          conv_lhs => rw [hb']
          exact bw_two_mul (b / 2)
        rw [hsum, bw_two_mul, hwa, hwb]
        exact ih (a / 2) hdiv (b / 2)
      · have hsum : a + b = 2 * (a / 2 + b / 2) + 1 := by omega
        have ha' : a = 2 * (a / 2) := by omega
        have hb' : b = 2 * (b / 2) + 1 := by omega
        rw [hsum, bw_two_mul_add_one]
        have hrec := ih (a / 2) hdiv (b / 2)
        have hwa : binWeight a = binWeight (a / 2) := by
          conv_lhs => rw [ha']
          exact bw_two_mul (a / 2)
        have hwb : binWeight b = binWeight (b / 2) + 1 := by
          conv_lhs => rw [hb']
          exact bw_two_mul_add_one (b / 2)
        omega
      · have hsum : a + b = 2 * (a / 2 + b / 2) + 1 := by omega
        have ha' : a = 2 * (a / 2) + 1 := by omega
        have hb' : b = 2 * (b / 2) := by omega
        rw [hsum, bw_two_mul_add_one]
        have hrec := ih (a / 2) hdiv (b / 2)
        have hwa : binWeight a = binWeight (a / 2) + 1 := by
          conv_lhs => rw [ha']
          exact bw_two_mul_add_one (a / 2)
        have hwb : binWeight b = binWeight (b / 2) := by
          conv_lhs => rw [hb']
          exact bw_two_mul (b / 2)
        omega
      · have hsum : a + b = 2 * (a / 2 + b / 2 + 1) := by omega
        have ha' : a = 2 * (a / 2) + 1 := by omega
        have hb' : b = 2 * (b / 2) + 1 := by omega
        rw [hsum, bw_two_mul]
        have hsucc := bw_succ_le (a / 2 + b / 2)
        have hrec := ih (a / 2) hdiv (b / 2)
        have hwa : binWeight a = binWeight (a / 2) + 1 := by
          conv_lhs => rw [ha']
          exact bw_two_mul_add_one (a / 2)
        have hwb : binWeight b = binWeight (b / 2) + 1 := by
          conv_lhs => rw [hb']
          exact bw_two_mul_add_one (b / 2)
        omega

private theorem bw_two_pow (i : ℕ) : binWeight (2 ^ i) = 1 := by
  induction i with
  | zero =>
    change binWeight (2 * 0 + 1) = 1
    rw [bw_two_mul_add_one, bw_zero]
  | succ i ih =>
    have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by ring
    rw [hpow, bw_two_mul, ih]

private theorem bw_seven : binWeight 7 = 3 := by
  have h : (7 : ℕ) = 2 * (2 * (2 * 0 + 1) + 1) + 1 := by norm_num
  rw [h, bw_two_mul_add_one, bw_two_mul_add_one, bw_two_mul_add_one, bw_zero]

private theorem bw_eleven : binWeight 11 = 3 := by
  have h : (11 : ℕ) = 2 * (2 * (2 * (2 * 0 + 1)) + 1) + 1 := by norm_num
  rw [h, bw_two_mul_add_one, bw_two_mul_add_one, bw_two_mul, bw_two_mul_add_one, bw_zero]

private theorem bw_fifteen : binWeight 15 = 4 := by
  have h : (15 : ℕ) = 2 * (2 * (2 * (2 * 0 + 1) + 1) + 1) + 1 := by norm_num
  rw [h, bw_two_mul_add_one, bw_two_mul_add_one, bw_two_mul_add_one, bw_two_mul_add_one,
    bw_zero]

private theorem bw_le_three_of_lt_sixteen {n : ℕ} (hn : n < 16) :
    binWeight n ≤ 3 ∨ n = 15 := by
  have hw0 := bw_eq_half_add_mod n
  have hw1 := bw_eq_half_add_mod (n / 2)
  have hw2 := bw_eq_half_add_mod (n / 4)
  have hd4 : n / 2 / 2 = n / 4 := by omega
  have hd8 : n / 4 / 2 = n / 8 := by omega
  rw [hd4] at hw1
  rw [hd8] at hw2
  have h3 : n / 8 = 0 ∨ n / 8 = 1 := by omega
  have hw3 : binWeight (n / 8) = n / 8 := by
    rcases h3 with h | h
    · rw [h, bw_zero]
    · rw [h]
      change binWeight (2 * 0 + 1) = 1
      rw [bw_two_mul_add_one, bw_zero]
  omega

/-! ## 2. Parity Split, Weight-`≤ 1` Rigidity, & `[0, 8)` Involutions -/

private theorem finset_parity_split (E : Finset ℕ) :
    ∃ E0 E1 : Finset ℕ, (∀ x ∈ E0, 2 * x ∈ E) ∧ (∀ x ∈ E1, 2 * x + 1 ∈ E) ∧
      E.card = E0.card + E1.card := by
  refine ⟨(E.filter (fun x => x % 2 = 0)).image (· / 2),
    (E.filter (fun x => ¬ x % 2 = 0)).image (· / 2), ?_, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [Finset.mem_filter] at hy
    have hy2 : 2 * (y / 2) = y := by omega
    rw [hy2]
    exact hy.1
  · intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [Finset.mem_filter] at hy
    have hy2 : 2 * (y / 2) + 1 = y := by omega
    rw [hy2]
    exact hy.1
  · have h1 : ((E.filter (fun x => x % 2 = 0)).image (· / 2)).card =
        (E.filter (fun x => x % 2 = 0)).card := by
      apply Finset.card_image_of_injOn
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_filter] at ha hb
      simp only at hab
      omega
    have h2 : ((E.filter (fun x => ¬ x % 2 = 0)).image (· / 2)).card =
        (E.filter (fun x => ¬ x % 2 = 0)).card := by
      apply Finset.card_image_of_injOn
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_filter] at ha hb
      simp only at hab
      omega
    rw [h1, h2]
    exact (Finset.card_filter_add_card_filter_not _).symm

private theorem bw_pos_of_pos (n : ℕ) (hn : 0 < n) : 0 < binWeight n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [bw_eq_half_add_mod]
    rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
    · have := ih (n / 2) (Nat.div_lt_self hn (by norm_num)) (by omega)
      omega
    · omega

private theorem bw_le_one_cases (n : ℕ) (h : binWeight n ≤ 1) : n = 0 ∨ ∃ i, n = 2 ^ i := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Or.inl rfl
    · right
      have hw := bw_eq_half_add_mod n
      rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
      · have hlt : n / 2 < n := Nat.div_lt_self hn (by norm_num)
        rcases ih (n / 2) hlt (by omega) with h0 | ⟨i, hi⟩
        · omega
        · refine ⟨i + 1, ?_⟩
          rw [pow_succ]
          omega
      · have hpos : ¬ 0 < n / 2 := by
          intro hp
          have := bw_pos_of_pos (n / 2) hp
          omega
        refine ⟨0, ?_⟩
        rw [pow_zero]
        omega

private theorem bw_le_one_dbl {m n : ℕ} (hm : binWeight m ≤ 1) (hn : binWeight n ≤ 1) :
    m = 0 ∨ n ≤ m ∨ 2 * m ≤ n := by
  rcases bw_le_one_cases m hm with rfl | ⟨i, rfl⟩
  · exact Or.inl rfl
  rcases bw_le_one_cases n hn with rfl | ⟨j, rfl⟩
  · exact Or.inr (Or.inl (Nat.zero_le _))
  rcases le_or_gt j i with hji | hij
  · exact Or.inr (Or.inl (Nat.pow_le_pow_right (by norm_num) hji))
  · right; right
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show i + 1 ≤ j from hij)
    rw [pow_succ] at this
    omega

private theorem bw_le_one_eq_of_size_eq {m n : ℕ} (hm : binWeight m ≤ 1)
    (hn : binWeight n ≤ 1) (h : m.size = n.size) : m = n := by
  rcases bw_le_one_cases m hm with rfl | ⟨i, rfl⟩ <;>
    rcases bw_le_one_cases n hn with rfl | ⟨j, rfl⟩
  · rfl
  · rw [Nat.size_zero, Nat.size_pow] at h
    omega
  · rw [Nat.size_zero, Nat.size_pow] at h
    omega
  · rw [Nat.size_pow, Nat.size_pow] at h
    rw [show i = j by omega]

private theorem pop1_clique_card_le_two (c : ℕ) (_hc : c ≤ 1) (S : Finset ℕ)
    (h : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → binWeight (a + b + c) ≤ 1) : S.card ≤ 2 := by
  by_contra hcon
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp (show 2 < S.card by omega)
  have h1 := h x hx y hy hxy
  have h2 := h x hx z hz hxz
  have h3 := h y hy z hz hyz
  have d1 := bw_le_one_dbl h1 h2
  have d2 := bw_le_one_dbl h2 h1
  have d3 := bw_le_one_dbl h1 h3
  have d4 := bw_le_one_dbl h3 h1
  have d5 := bw_le_one_dbl h2 h3
  have d6 := bw_le_one_dbl h3 h2
  omega

private theorem w1_biclique_degree (r c b : ℕ) (hc : c ≤ 1) (hb : b < 2 ^ r) (A : Finset ℕ)
    (hA : ∀ a ∈ A, a < 2 ^ r) (h : ∀ a ∈ A, binWeight (a + b + c) ≤ 1) :
    A.card ≤ r + 1 := by
  by_cases hbc : b + c = 0
  · have key : A.card ≤ (Finset.range (r + 1)).card := by
      apply Finset.card_le_card_of_injOn (fun a => Nat.size (a + b + c))
      · intro a ha
        simp only [Finset.coe_range, Set.mem_Iio]
        have hlt := hA a ha
        have : Nat.size (a + b + c) ≤ r := Nat.size_le.mpr (by omega)
        omega
      · intro a ha a' ha' heq
        have heq' : Nat.size (a + b + c) = Nat.size (a' + b + c) := heq
        have := bw_le_one_eq_of_size_eq (h a ha) (h a' ha') heq'
        omega
    simpa using key
  · have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [pow_succ]; ring
    have key : A.card ≤ (Finset.range (r + 1)).card := by
      apply Finset.card_le_card_of_injOn (fun a => Nat.size (a + b + c) - 1)
      · intro a ha
        simp only [Finset.coe_range, Set.mem_Iio]
        have hlt := hA a ha
        have : Nat.size (a + b + c) ≤ r + 1 := Nat.size_le.mpr (by omega)
        omega
      · intro a ha a' ha' heq
        have heq' : Nat.size (a + b + c) - 1 = Nat.size (a' + b + c) - 1 := heq
        have p1 : 0 < Nat.size (a + b + c) := Nat.size_pos.mpr (by omega)
        have p2 : 0 < Nat.size (a' + b + c) := Nat.size_pos.mpr (by omega)
        have := bw_le_one_eq_of_size_eq (h a ha) (h a' ha') (by omega)
        omega
    simpa using key

private theorem w1_two_by_two_sorted (c a a' b b' : ℕ) (ha : a < a') (hb : b < b')
    (h11 : binWeight (a + b + c) ≤ 1) (h12 : binWeight (a + b' + c) ≤ 1)
    (h21 : binWeight (a' + b + c) ≤ 1) (h22 : binWeight (a' + b' + c) ≤ 1) :
    c = 0 ∧ a = 0 ∧ b = 0 ∧ a' = b' := by
  have d1 := bw_le_one_dbl h11 h12
  have d2 := bw_le_one_dbl h12 h22
  have d3 := bw_le_one_dbl h21 h22
  have d4 := bw_le_one_dbl h12 h21
  have d5 := bw_le_one_dbl h21 h12
  omega

private theorem w1_two_by_two (c a a' b b' : ℕ) (ha : a ≠ a') (hb : b ≠ b')
    (h11 : binWeight (a + b + c) ≤ 1) (h12 : binWeight (a + b' + c) ≤ 1)
    (h21 : binWeight (a' + b + c) ≤ 1) (h22 : binWeight (a' + b' + c) ≤ 1) :
    a + a' = b + b' := by
  rcases Nat.lt_or_gt_of_ne ha with ha | ha <;> rcases Nat.lt_or_gt_of_ne hb with hb | hb
  · have := w1_two_by_two_sorted c a a' b b' ha hb h11 h12 h21 h22
    omega
  · have := w1_two_by_two_sorted c a a' b' b ha hb h12 h11 h22 h21
    omega
  · have := w1_two_by_two_sorted c a' a b b' ha hb h21 h22 h11 h12
    omega
  · have := w1_two_by_two_sorted c a' a b' b ha hb h22 h21 h12 h11
    omega

private theorem w1_biclique_no_three_two (c : ℕ) (X Y : Finset ℕ)
    (h : ∀ x ∈ X, ∀ y ∈ Y, binWeight (x + y + c) ≤ 1) (hX : 2 < X.card)
    (hY : 2 ≤ Y.card) : False := by
  obtain ⟨x1, hx1, x2, hx2, x3, hx3, h12, h13, h23⟩ := Finset.two_lt_card.mp hX
  obtain ⟨y1, hy1, y2, hy2, hy⟩ := Finset.one_lt_card.mp (by omega : 1 < Y.card)
  have e1 := w1_two_by_two c x1 x2 y1 y2 h12 hy (h _ hx1 _ hy1) (h _ hx1 _ hy2)
    (h _ hx2 _ hy1) (h _ hx2 _ hy2)
  have e2 := w1_two_by_two c x1 x3 y1 y2 h13 hy (h _ hx1 _ hy1) (h _ hx1 _ hy2)
    (h _ hx3 _ hy1) (h _ hx3 _ hy2)
  have e3 := w1_two_by_two c x2 x3 y1 y2 h23 hy (h _ hx2 _ hy1) (h _ hx2 _ hy2)
    (h _ hx3 _ hy1) (h _ hx3 _ hy2)
  omega

private theorem w1_biclique_small (c : ℕ) (_hc : c ≤ 1) (A B : Finset ℕ)
    (h : ∀ a ∈ A, ∀ b ∈ B, binWeight (a + b + c) ≤ 1)
    (hA : 2 ≤ A.card) (hB : 2 ≤ B.card) : A.card = 2 ∧ B.card = 2 := by
  refine ⟨?_, ?_⟩
  · by_contra hne
    exact w1_biclique_no_three_two c A B h (by omega) hB
  · by_contra hne
    refine w1_biclique_no_three_two c B A (fun x hx y hy => ?_) (by omega) hA
    rw [show x + y + c = y + x + c by ring]
    exact h y hy x hx

private theorem card_add_card_le_of_inj (n : ℕ) (f : ℕ → ℕ) (hf : ∀ x < n, f x < n)
    (hinj : ∀ x < n, ∀ y < n, f x = f y → x = y) (E O : Finset ℕ)
    (hE : ∀ x ∈ E, x < n) (hO : ∀ y ∈ O, y < n) (hd : ∀ x ∈ E, f x ∉ O) :
    E.card + O.card ≤ n := by
  have hc : (E.image f).card = E.card :=
    Finset.card_image_of_injOn (fun x hx y hy hxy => hinj x (hE x hx) y (hE y hy) hxy)
  have hdisj : Disjoint (E.image f) O := by
    rw [Finset.disjoint_left]
    intro z hz hzO
    rw [Finset.mem_image] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact hd x hx hzO
  have hsub : E.image f ∪ O ⊆ Finset.range n := by
    intro z hz
    rw [Finset.mem_union, Finset.mem_image] at hz
    rw [Finset.mem_range]
    rcases hz with ⟨x, hx, rfl⟩ | hz
    · exact hf x (hE x hx)
    · exact hO z hz
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hc, Finset.card_range] at this
  exact this

private theorem pop2_clique_card_le_four_of_lt_eight (S : Finset ℕ) (hS : ∀ x ∈ S, x < 2 ^ 3)
    (h : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → binWeight (a + b) ≤ 2) : S.card ≤ 4 := by
  norm_num at hS
  have := card_add_card_le_of_inj 8 (fun x => 7 - x) (fun x _ => by show 7 - x < 8; omega)
    (fun x hx y hy hxy => by
      have hxy' : 7 - x = 7 - y := hxy
      omega) S S hS hS (by
      intro x hx hxO
      have hx8 := hS x hx
      have := h x hx (7 - x) hxO (by omega)
      rw [show x + (7 - x) = 7 by omega, bw_seven] at this
      omega)
  omega

private theorem pop2_biclique_base (E O : Finset ℕ) (hE : ∀ x ∈ E, x < 2 ^ 3)
    (hO : ∀ y ∈ O, y < 2 ^ 3) (h : ∀ x ∈ E, ∀ y ∈ O, binWeight (x + y) ≤ 2) :
    E.card + O.card ≤ 8 := by
  norm_num at hE hO
  exact card_add_card_le_of_inj 8 (fun x => 7 - x) (fun x _ => by show 7 - x < 8; omega)
    (fun x hx y hy hxy => by
      have hxy' : 7 - x = 7 - y := hxy
      omega) E O hE hO (by
      intro x hx hxO
      have hx8 := hE x hx
      have := h x hx (7 - x) hxO
      rw [show x + (7 - x) = 7 by omega, bw_seven] at this
      omega)

private theorem pop2_shifted_biclique_base (E O : Finset ℕ) (hE : ∀ x ∈ E, x < 2 ^ 3)
    (hO : ∀ y ∈ O, y < 2 ^ 3) (h : ∀ x ∈ E, ∀ y ∈ O, binWeight (x + y + 1) ≤ 2) :
    E.card + O.card ≤ 8 := by
  norm_num at hE hO
  have hsum : ∀ x < 8,
      x + (if x = 3 then 7 else if x = 7 then 3 else 6 - x) + 1 = 7 ∨
      x + (if x = 3 then 7 else if x = 7 then 3 else 6 - x) + 1 = 11 := by
    intro x hx
    split_ifs <;> omega
  exact card_add_card_le_of_inj 8 (fun x => if x = 3 then 7 else if x = 7 then 3 else 6 - x)
    (fun x _ => by
      show (if x = 3 then 7 else if x = 7 then 3 else 6 - x) < 8
      split_ifs <;> omega)
    (fun x hx y hy hxy => by
      have hxy' : (if x = 3 then 7 else if x = 7 then 3 else 6 - x) =
          (if y = 3 then 7 else if y = 7 then 3 else 6 - y) := hxy
      split_ifs at hxy' <;> omega) E O hE hO (by
      intro x hx hxO
      have hx8 := hE x hx
      have := h x hx _ hxO
      rcases hsum x hx8 with h7 | h11
      · rw [h7, bw_seven] at this
        omega
      · rw [h11, bw_eleven] at this
        omega)

/-! ## 3. Coupled Bipartite Induction & Clique Induction Helpers -/

private theorem half_lt_of_mem {r u : ℕ} {E E0 : Finset ℕ} (hE : ∀ x ∈ E, x < 2 ^ (r + 1))
    (h : ∀ x ∈ E0, 2 * x + u ∈ E) : ∀ x ∈ E0, x < 2 ^ r := by
  intro x hx
  have := hE _ (h x hx)
  rw [pow_succ] at this
  omega

private theorem rel_transport {E O E' O' : Finset ℕ} {c w : ℕ} (u v d e : ℕ)
    (hE : ∀ x ∈ E', 2 * x + u ∈ E) (hO : ∀ y ∈ O', 2 * y + v ∈ O)
    (h : ∀ x ∈ E, ∀ y ∈ O, binWeight (x + y + c) ≤ w)
    (hd : u + v + c = 2 * d + e) (he : e ≤ 1) :
    ∀ x ∈ E', ∀ y ∈ O', binWeight (x + y + d) + e ≤ w := by
  intro x hx y hy
  have := h _ (hE x hx) _ (hO y hy)
  have hs : 2 * x + u + (2 * y + v) + c = 2 * (x + y + d) + e := by omega
  rw [hs] at this
  rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
  · rw [Nat.add_zero, bw_two_mul] at this
    omega
  · rw [bw_two_mul_add_one] at this
    exact this

private theorem w1_biclique_constraints (r c : ℕ) (hc : c ≤ 1) (A B : Finset ℕ)
    (hA : ∀ a ∈ A, a < 2 ^ r) (hB : ∀ b ∈ B, b < 2 ^ r)
    (h : ∀ a ∈ A, ∀ b ∈ B, binWeight (a + b + c) ≤ 1) :
    (2 ≤ A.card → 2 ≤ B.card → A.card = 2 ∧ B.card = 2) ∧
    (1 ≤ B.card → A.card ≤ r + 1) ∧ (1 ≤ A.card → B.card ≤ r + 1) := by
  refine ⟨w1_biclique_small c hc A B h, ?_, ?_⟩
  · intro hB1
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
    exact w1_biclique_degree r c b hc (hB b hb) A hA (fun a ha => h a ha b hb)
  · intro hA1
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    exact w1_biclique_degree r c a hc (hA a ha) B hB (fun b hb => by
      have := h a ha b hb
      rwa [Nat.add_comm a b] at this)

private def Pop2BicliqueBound (m c : ℕ) : Prop :=
  ∀ E O : Finset ℕ, (∀ x ∈ E, x < 2 ^ m) → (∀ y ∈ O, y < 2 ^ m) → 2 ≤ E.card → 2 ≤ O.card →
    (∀ x ∈ E, ∀ y ∈ O, binWeight (x + y + c) ≤ 2) → E.card + O.card ≤ 2 * m + 2

private theorem pop2_step_arith (r e0 e1 o0 o1 : ℕ) (hr : 3 ≤ r) (hE : 2 ≤ e0 + e1)
    (hO : 2 ≤ o0 + o1)
    (P00 : 2 ≤ e0 → 2 ≤ o0 → e0 + o0 ≤ 2 * r + 2)
    (P11 : 2 ≤ e1 → 2 ≤ o1 → e1 + o1 ≤ 2 * r + 2)
    (S01 : 2 ≤ e0 → 2 ≤ o1 → e0 = 2 ∧ o1 = 2)
    (D01a : 1 ≤ o1 → e0 ≤ r + 1) (D01b : 1 ≤ e0 → o1 ≤ r + 1)
    (S10 : 2 ≤ e1 → 2 ≤ o0 → e1 = 2 ∧ o0 = 2)
    (D10a : 1 ≤ o0 → e1 ≤ r + 1) (D10b : 1 ≤ e1 → o0 ≤ r + 1) :
    e0 + e1 + o0 + o1 ≤ 2 * r + 4 := by
  omega

private theorem pop2_biclique_step (r : ℕ) (hr : 3 ≤ r) (h0 : Pop2BicliqueBound r 0)
    (h1 : Pop2BicliqueBound r 1) :
    Pop2BicliqueBound (r + 1) 0 ∧ Pop2BicliqueBound (r + 1) 1 := by
  constructor
  · intro E O hE hO hE2 hO2 hc
    obtain ⟨E0, E1, hE0, hE1, hEc⟩ := finset_parity_split E
    obtain ⟨O0, O1, hO0, hO1, hOc⟩ := finset_parity_split O
    have hE0' : ∀ x ∈ E0, 2 * x + 0 ∈ E := by simpa using hE0
    have hO0' : ∀ y ∈ O0, 2 * y + 0 ∈ O := by simpa using hO0
    have bE0 := half_lt_of_mem hE hE0'
    have bE1 := half_lt_of_mem hE hE1
    have bO0 := half_lt_of_mem hO hO0'
    have bO1 := half_lt_of_mem hO hO1
    have t00 := rel_transport 0 0 0 0 hE0' hO0' hc (by omega) (by omega)
    have t11 := rel_transport 1 1 1 0 hE1 hO1 hc (by omega) (by omega)
    have t01 := rel_transport 0 1 0 1 hE0' hO1 hc (by omega) (by omega)
    have t10 := rel_transport 1 0 0 1 hE1 hO0' hc (by omega) (by omega)
    have P00 : 2 ≤ E0.card → 2 ≤ O0.card → E0.card + O0.card ≤ 2 * r + 2 := fun a b =>
      h0 E0 O0 bE0 bO0 a b (fun x hx y hy => by have := t00 x hx y hy; omega)
    have P11 : 2 ≤ E1.card → 2 ≤ O1.card → E1.card + O1.card ≤ 2 * r + 2 := fun a b =>
      h1 E1 O1 bE1 bO1 a b (fun x hx y hy => by have := t11 x hx y hy; omega)
    have s01 := w1_biclique_constraints r 0 (by omega) E0 O1 bE0 bO1
      (fun x hx y hy => by have := t01 x hx y hy; omega)
    have s10 := w1_biclique_constraints r 0 (by omega) E1 O0 bE1 bO0
      (fun x hx y hy => by have := t10 x hx y hy; omega)
    have := pop2_step_arith r _ _ _ _ hr (by omega) (by omega) P00 P11 s01.1 s01.2.1 s01.2.2
      s10.1 s10.2.1 s10.2.2
    omega
  · intro E O hE hO hE2 hO2 hc
    obtain ⟨E0, E1, hE0, hE1, hEc⟩ := finset_parity_split E
    obtain ⟨O0, O1, hO0, hO1, hOc⟩ := finset_parity_split O
    have hE0' : ∀ x ∈ E0, 2 * x + 0 ∈ E := by simpa using hE0
    have hO0' : ∀ y ∈ O0, 2 * y + 0 ∈ O := by simpa using hO0
    have bE0 := half_lt_of_mem hE hE0'
    have bE1 := half_lt_of_mem hE hE1
    have bO0 := half_lt_of_mem hO hO0'
    have bO1 := half_lt_of_mem hO hO1
    have t00 := rel_transport 0 0 0 1 hE0' hO0' hc (by omega) (by omega)
    have t11 := rel_transport 1 1 1 1 hE1 hO1 hc (by omega) (by omega)
    have t01 := rel_transport 0 1 1 0 hE0' hO1 hc (by omega) (by omega)
    have t10 := rel_transport 1 0 1 0 hE1 hO0' hc (by omega) (by omega)
    have Q01 : 2 ≤ E0.card → 2 ≤ O1.card → E0.card + O1.card ≤ 2 * r + 2 := fun a b =>
      h1 E0 O1 bE0 bO1 a b (fun x hx y hy => by have := t01 x hx y hy; omega)
    have Q10 : 2 ≤ E1.card → 2 ≤ O0.card → E1.card + O0.card ≤ 2 * r + 2 := fun a b =>
      h1 E1 O0 bE1 bO0 a b (fun x hx y hy => by have := t10 x hx y hy; omega)
    have s00 := w1_biclique_constraints r 0 (by omega) E0 O0 bE0 bO0
      (fun x hx y hy => by have := t00 x hx y hy; omega)
    have s11 := w1_biclique_constraints r 1 (by omega) E1 O1 bE1 bO1
      (fun x hx y hy => by have := t11 x hx y hy; omega)
    have := pop2_step_arith r _ _ _ _ hr (by omega) (by omega) Q01 Q10 s00.1 s00.2.1 s00.2.2
      s11.1 s11.2.1 s11.2.2
    omega

private theorem pop2_biclique_bounds (m : ℕ) (hm : 3 ≤ m) :
    Pop2BicliqueBound m 0 ∧ Pop2BicliqueBound m 1 := by
  induction m, hm using Nat.le_induction with
  | base =>
    refine ⟨fun E O hE hO _ _ h => ?_, fun E O hE hO _ _ h => ?_⟩
    · have := pop2_biclique_base E O hE hO (by simpa using h)
      omega
    · have := pop2_shifted_biclique_base E O hE hO h
      omega
  | succ r hr ih => exact pop2_biclique_step r hr ih.1 ih.2

private theorem shifted_pop2_clique_card_le_four (S : Finset ℕ)
    (h : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → binWeight (a + b + 1) ≤ 2) : S.card ≤ 4 := by
  obtain ⟨E, O, hE0, hO1, hc⟩ := finset_parity_split S
  have h1 : E.card ≤ 2 := pop1_clique_card_le_two 0 (by omega) E (by
    intro a ha b hb hab
    have := h _ (hE0 a ha) _ (hE0 b hb) (by omega)
    rw [show 2 * a + 2 * b + 1 = 2 * (a + b + 0) + 1 by ring, bw_two_mul_add_one] at this
    omega)
  have h2 : O.card ≤ 2 := pop1_clique_card_le_two 1 (by omega) O (by
    intro a ha b hb hab
    have := h _ (hO1 a ha) _ (hO1 b hb) (by omega)
    rw [show 2 * a + 1 + (2 * b + 1) + 1 = 2 * (a + b + 1) + 1 by ring,
      bw_two_mul_add_one] at this
    omega)
  omega

private theorem pop3_clique_parity_split (k : ℕ) (hk : 1 ≤ k) (S : Finset ℕ)
    (hbound : ∀ x ∈ S, x < 2 ^ k) (hclq : IsPop3SumClique S) :
    ∃ E O : Finset ℕ, (∀ x ∈ E, x < 2 ^ (k - 1)) ∧ (∀ y ∈ O, y < 2 ^ (k - 1)) ∧
      IsPop3SumClique E ∧
      (∀ a ∈ O, ∀ b ∈ O, a ≠ b → binWeight (a + b + 1) ≤ 3) ∧
      (∀ x ∈ E, ∀ y ∈ O, binWeight (x + y) ≤ 2) ∧
      S.card = E.card + O.card := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨E, O, hE0, hO1, hc⟩ := finset_parity_split S
  have hE0' : ∀ x ∈ E, 2 * x + 0 ∈ S := by simpa using hE0
  rw [Nat.add_sub_cancel]
  refine ⟨E, O, half_lt_of_mem hbound hE0', half_lt_of_mem hbound hO1, ?_, ?_, ?_, hc⟩
  · intro a ha b hb hab
    have := hclq _ (hE0 a ha) _ (hE0 b hb) (by omega)
    rwa [show 2 * a + 2 * b = 2 * (a + b) by ring, bw_two_mul] at this
  · intro a ha b hb hab
    have := hclq _ (hO1 a ha) _ (hO1 b hb) (by omega)
    rwa [show 2 * a + 1 + (2 * b + 1) = 2 * (a + b + 1) by ring, bw_two_mul] at this
  · intro x hx y hy
    have := hclq _ (hE0 x hx) _ (hO1 y hy) (by omega)
    rw [show 2 * x + (2 * y + 1) = 2 * (x + y) + 1 by ring, bw_two_mul_add_one] at this
    omega

/-! ## 4. Compared Public Theorems (C01–C09, Matching `Challenge.lean`) -/

/-- Base case `k = 4`: any popcount-`≤ 3` sum clique in `[0, 2^4)` has size at most `8`. -/
theorem pop3_clique_card_le_eight_of_lt_sixteen (S : Finset ℕ)
    (hbound : ∀ x ∈ S, x < 2 ^ 4) (hclq : IsPop3SumClique S) :
    S.card ≤ 8 := by
  have hb : ∀ x ∈ S, x < 16 := by
    intro x hx
    have := hbound x hx
    norm_num at this
    exact this
  have key : S.card ≤ (Finset.range 8).card := by
    apply Finset.card_le_card_of_injOn (fun x => if x < 8 then x else 15 - x)
    · intro x hx
      have := hb x hx
      simp only [Finset.coe_range, Set.mem_Iio, Finset.mem_coe, Finset.mem_range]
      split_ifs <;> omega
    · intro a ha b hb' hab
      have ha16 := hb a ha
      have hb16 := hb b hb'
      by_contra hne
      have hsum : a + b = 15 := by
        simp only at hab
        split_ifs at hab <;> omega
      have := hclq a ha b hb' hne
      rw [hsum, bw_fifteen] at this
      omega
  simpa using key

/-- Unshifted popcount-`≤ 2` bipartite cross-sum bound on `[0, 2^m)` (`m ≥ 3`). -/
theorem pop2_biclique_card_le (m : ℕ) (hm : 3 ≤ m) (E O : Finset ℕ)
    (hE : ∀ x ∈ E, x < 2 ^ m) (hO : ∀ y ∈ O, y < 2 ^ m)
    (hE2 : 2 ≤ E.card) (hO2 : 2 ≤ O.card)
    (hcross : ∀ x ∈ E, ∀ y ∈ O, binWeight (x + y) ≤ 2) :
    E.card + O.card ≤ 2 * m + 2 :=
  (pop2_biclique_bounds m hm).1 E O hE hO hE2 hO2 (by simpa using hcross)

/-- Shifted popcount-`≤ 2` bipartite cross-sum bound on `[0, 2^m)` (`m ≥ 3`). -/
theorem pop2_shifted_biclique_card_le (m : ℕ) (hm : 3 ≤ m) (E O : Finset ℕ)
    (hE : ∀ x ∈ E, x < 2 ^ m) (hO : ∀ y ∈ O, y < 2 ^ m)
    (hE2 : 2 ≤ E.card) (hO2 : 2 ≤ O.card)
    (hcross : ∀ x ∈ E, ∀ y ∈ O, binWeight (x + y + 1) ≤ 2) :
    E.card + O.card ≤ 2 * m + 2 :=
  (pop2_biclique_bounds m hm).2 E O hE hO hE2 hO2 hcross

/-- Popcount-`≤ 2` sum cliques in `[0, 2^k)` (`k ≥ 3`) have size at most `k + 1`. -/
theorem pop2_clique_card_le (k : ℕ) (hk : 3 ≤ k) (S : Finset ℕ)
    (hS : ∀ x ∈ S, x < 2 ^ k)
    (h : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → binWeight (a + b) ≤ 2) :
    S.card ≤ k + 1 := by
  induction k, hk using Nat.le_induction generalizing S with
  | base => exact pop2_clique_card_le_four_of_lt_eight S hS h
  | succ k hk ih =>
    obtain ⟨E, O, hE0, hO1, hc⟩ := finset_parity_split S
    have hE0' : ∀ x ∈ E, 2 * x + 0 ∈ S := by simpa using hE0
    have bE := half_lt_of_mem hS hE0'
    have hEc : ∀ a ∈ E, ∀ b ∈ E, a ≠ b → binWeight (a + b) ≤ 2 := by
      intro a ha b hb hab
      have := h _ (hE0 a ha) _ (hE0 b hb) (by omega)
      rwa [show 2 * a + 2 * b = 2 * (a + b) by ring, bw_two_mul] at this
    have hOc : ∀ a ∈ O, ∀ b ∈ O, a ≠ b → binWeight (a + b + 1) ≤ 2 := by
      intro a ha b hb hab
      have := h _ (hO1 a ha) _ (hO1 b hb) (by omega)
      rwa [show 2 * a + 1 + (2 * b + 1) = 2 * (a + b + 1) by ring, bw_two_mul] at this
    have hx : ∀ a ∈ E, ∀ b ∈ O, binWeight (a + b + 0) ≤ 1 := by
      intro a ha b hb
      have := h _ (hE0 a ha) _ (hO1 b hb) (by omega)
      rw [show 2 * a + (2 * b + 1) = 2 * (a + b + 0) + 1 by ring, bw_two_mul_add_one] at this
      omega
    have h1 := ih E bE hEc
    have h2 := shifted_pop2_clique_card_le_four O hOc
    by_cases hE2 : 2 ≤ E.card
    · by_cases hO2 : 2 ≤ O.card
      · have := w1_biclique_small 0 (by omega) E O hx hE2 hO2
        omega
      · omega
    · omega

/-- Shifted popcount-`≤ 3` sum cliques in `[0, 2^m)` (`m ≥ 4`) have size at most `m + 4`. -/
theorem shifted_pop3_clique_card_le (m : ℕ) (hm : 4 ≤ m) (O : Finset ℕ)
    (hbound : ∀ y ∈ O, y < 2 ^ m)
    (hclq : ∀ a ∈ O, ∀ b ∈ O, a ≠ b → binWeight (a + b + 1) ≤ 3) :
    O.card ≤ m + 4 := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨E, O', hE0, hO1, hc⟩ := finset_parity_split O
  have hE0' : ∀ x ∈ E, 2 * x + 0 ∈ O := by simpa using hE0
  have h1 := pop2_clique_card_le m' (by omega) E (half_lt_of_mem hbound hE0') (by
    intro a ha b hb hab
    have := hclq _ (hE0 a ha) _ (hE0 b hb) (by omega)
    rw [show 2 * a + 2 * b + 1 = 2 * (a + b) + 1 by ring, bw_two_mul_add_one] at this
    omega)
  have h2 := shifted_pop2_clique_card_le_four O' (by
    intro a ha b hb hab
    have := hclq _ (hO1 a ha) _ (hO1 b hb) (by omega)
    rw [show 2 * a + 1 + (2 * b + 1) + 1 = 2 * (a + b + 1) + 1 by ring,
      bw_two_mul_add_one] at this
    omega)
  omega

/-- Main theorem: every popcount-`≤ 3` sum clique in `[0, 2^k)` (`k ≥ 4`) has size `≤ 2k`. -/
theorem additive_popcount_three_kleitman (k : ℕ) (hk : 4 ≤ k)
    (S : Finset ℕ) (hbound : ∀ x ∈ S, x < 2 ^ k)
    (hclq : IsPop3SumClique S) :
    S.card ≤ 2 * k := by
  induction k, hk using Nat.le_induction generalizing S with
  | base => exact pop3_clique_card_le_eight_of_lt_sixteen S hbound hclq
  | succ k hk ih =>
    obtain ⟨E, O, hE, hO, hEc, hOc, hcross, hcard⟩ :=
      pop3_clique_parity_split (k + 1) (by omega) S hbound hclq
    rw [Nat.add_sub_cancel] at hE hO
    by_cases hOs : O.card ≤ 2
    · have := ih E hE hEc
      omega
    · by_cases hEs : E.card ≤ 1
      · have := shifted_pop3_clique_card_le k hk O hO hOc
        omega
      · have := pop2_biclique_card_le k (by omega) E O hE hO (by omega) (by omega) hcross
        omega

/-- Universal sharpness: for every `k ≥ 4`, there exists a popcount-`≤ 3` sum clique
in `[0, 2^k)` of exact cardinality `2k`. -/
theorem sharpness_family (k : ℕ) (hk : 4 ≤ k) :
    ∃ S : Finset ℕ, (∀ x ∈ S, x < 2 ^ k) ∧ IsPop3SumClique S ∧ S.card = 2 * k := by
  let L : Finset ℕ := insert 0 ((Finset.range (k - 1)).image (fun i => 2 ^ i))
  let U : Finset ℕ :=
    insert (2 ^ (k - 1)) ((Finset.range (k - 1)).image (fun i => 2 ^ (k - 1) + 2 ^ i))
  refine ⟨L ∪ U, ?_, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_union] at hx
    rcases hx with hxL | hxU
    · rw [Finset.mem_insert, Finset.mem_image] at hxL
      rcases hxL with rfl | ⟨i, hi, rfl⟩
      · exact Nat.two_pow_pos k
      · rw [Finset.mem_range] at hi
        exact Nat.pow_lt_pow_right (by omega) (by omega)
    · rw [Finset.mem_insert, Finset.mem_image] at hxU
      rcases hxU with rfl | ⟨i, hi, rfl⟩
      · exact Nat.pow_lt_pow_right (by omega) (by omega)
      · rw [Finset.mem_range] at hi
        have h1 : 2 ^ i < 2 ^ (k - 1) := Nat.pow_lt_pow_right (by omega) hi
        have h2 : 2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ k := by
          have hk' : k = (k - 1) + 1 := by omega
          conv_rhs => rw [hk', pow_succ]
          omega
        omega
  · have hL_wt : ∀ x ∈ L, binWeight x ≤ 1 := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_image] at hx
      rcases hx with rfl | ⟨i, _, rfl⟩
      · simp [bw_zero]
      · simp [bw_two_pow]
    have hU_decomp : ∀ y ∈ U, ∃ r : ℕ, y = 2 ^ (k - 1) + r ∧ binWeight r ≤ 1 := by
      intro y hy
      rw [Finset.mem_insert, Finset.mem_image] at hy
      rcases hy with rfl | ⟨i, _, rfl⟩
      · exact ⟨0, by simp, by simp [bw_zero]⟩
      · exact ⟨2 ^ i, rfl, by simp [bw_two_pow]⟩
    have hU_wt : ∀ y ∈ U, binWeight y ≤ 2 := by
      intro y hy
      rcases hU_decomp y hy with ⟨r, rfl, hr⟩
      have h1 := bw_add_le (2 ^ (k - 1)) r
      rw [bw_two_pow] at h1
      omega
    intro a ha b hb _
    rw [Finset.mem_union] at ha hb
    rcases ha with haL | haU <;> rcases hb with hbL | hbU
    · have h1 := bw_add_le a b
      have := hL_wt a haL; have := hL_wt b hbL; omega
    · have h1 := bw_add_le a b
      have := hL_wt a haL; have := hU_wt b hbU; omega
    · have h1 := bw_add_le a b
      have := hU_wt a haU; have := hL_wt b hbL; omega
    · rcases hU_decomp a haU with ⟨ra, rfl, hra⟩
      rcases hU_decomp b hbU with ⟨rb, rfl, hrb⟩
      have hsum : (2 ^ (k - 1) + ra) + (2 ^ (k - 1) + rb) = 2 ^ k + (ra + rb) := by
        have hk' : k = (k - 1) + 1 := by omega
        have h2 : 2 ^ (k - 1) + 2 ^ (k - 1) = 2 ^ k := by
          conv_rhs => rw [hk', pow_succ]
          omega
        omega
      rw [hsum]
      have h1 := bw_add_le (2 ^ k) (ra + rb)
      have h2 := bw_add_le ra rb
      rw [bw_two_pow] at h1
      omega
  · have hL_lt : ∀ x ∈ L, x < 2 ^ (k - 1) := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_image] at hx
      rcases hx with rfl | ⟨i, hi, rfl⟩
      · exact Nat.two_pow_pos (k - 1)
      · rw [Finset.mem_range] at hi
        exact Nat.pow_lt_pow_right (by omega) hi
    have hU_ge : ∀ y ∈ U, 2 ^ (k - 1) ≤ y := by
      intro y hy
      rw [Finset.mem_insert, Finset.mem_image] at hy
      rcases hy with rfl | ⟨i, _, rfl⟩
      · exact le_rfl
      · exact Nat.le_add_right _ _
    have hdisj : Disjoint L U := by
      rw [Finset.disjoint_left]
      intro x hxL hxU
      have h1 := hL_lt x hxL
      have h2 := hU_ge x hxU
      omega
    have h0_not_mem : (0 : ℕ) ∉ (Finset.range (k - 1)).image (fun i => 2 ^ i) := by
      rw [Finset.mem_image]
      rintro ⟨i, _, hi⟩
      have := Nat.two_pow_pos i
      omega
    have hmid_not_mem :
        2 ^ (k - 1) ∉ (Finset.range (k - 1)).image (fun i => 2 ^ (k - 1) + 2 ^ i) := by
      rw [Finset.mem_image]
      rintro ⟨i, _, hi⟩
      have := Nat.two_pow_pos i
      omega
    have hinj1 : Function.Injective (fun i : ℕ => (2 : ℕ) ^ i) :=
      Nat.pow_right_injective (by omega)
    have hinj2 : Function.Injective (fun i : ℕ => 2 ^ (k - 1) + (2 : ℕ) ^ i) := by
      intro i j hij
      exact hinj1 (Nat.add_left_cancel hij)
    have hcardL : L.card = k := by
      dsimp only [L]
      rw [Finset.card_insert_of_notMem h0_not_mem, Finset.card_image_of_injective _ hinj1,
        Finset.card_range]
      omega
    have hcardU : U.card = k := by
      dsimp only [U]
      rw [Finset.card_insert_of_notMem hmid_not_mem, Finset.card_image_of_injective _ hinj2,
        Finset.card_range]
      omega
    rw [Finset.card_union_of_disjoint hdisj, hcardL, hcardU]
    omega

/-- Threshold sharpness at `k = 3`: `{0, 1, ..., 7}` is a popcount-`≤ 3` sum clique
in `[0, 2^3)` of size `8 > 2 · 3`. -/
theorem cutoff_k3_exceeds_six :
    ∃ S : Finset ℕ, (∀ x ∈ S, x < 2 ^ 3) ∧ IsPop3SumClique S ∧ S.card = 8 := by
  refine ⟨Finset.range 8, ?_, ?_, by simp⟩
  · intro x hx
    rw [Finset.mem_range] at hx
    omega
  · intro a ha b hb hab
    rw [Finset.mem_range] at ha hb
    rcases bw_le_three_of_lt_sixteen (n := a + b) (by omega) with h | h
    · exact h
    · omega

/-- Carry non-triviality at `k = 4`: there is an `8`-element popcount-`≤ 3` sum clique
in `[0, 2^4)` containing an element of binary weight `3`. -/
theorem carry_extremizer_k4 :
    ∃ S : Finset ℕ, (∀ x ∈ S, x < 2 ^ 4) ∧ IsPop3SumClique S ∧ S.card = 8 ∧
      ∃ x ∈ S, binWeight x = 3 := by
  let S : Finset ℕ := {0, 1, 2, 3, 4, 5, 7, 9}
  have hsum_cases : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → a + b = 16 ∨ a + b < 15 := by decide
  refine ⟨S, by decide, ?_, by decide, ⟨7, by decide, bw_seven⟩⟩
  intro a ha b hb hab
  rcases hsum_cases a ha b hb hab with h16 | hlt
  · rw [h16]
    have hpow : (16 : ℕ) = 2 ^ 4 := by norm_num
    rw [hpow, bw_two_pow]
    omega
  · rcases bw_le_three_of_lt_sixteen (n := a + b) (by omega) with h | h
    · exact h
    · omega

end AdditivePopcountKleitman
