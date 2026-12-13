# `AdditivePopcountKleitman`: Pure-Kernel Lean 4 Formalization (Sharp `2k` Bound for Binary Popcount-`≤ 3` Sum Cliques)

This library is a standalone, pure-kernel Lean 4 (`v4.35.0`) formalization for `additive-carry-kleitman-popcount-three`, packaged with a standalone Palomar Comparator specification (`Challenge.lean`, `Solution.lean`, `comparator.json`) and kernel-checked hypothesis-satisfiability and definition tests (`AdditivePopcountKleitman/Sanity.lean`). `Challenge.lean` intentionally holds the `9` Palomar Comparator specification `sorry` placeholders (`9/9` total claims, `7` `.lean` files total), while `Solution.lean` and all `11` explicitly queried public declarations across `Defs.lean` and `Basic.lean` compile under default kernel limits, depend solely on Lean 4's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and use zero `sorry`, `admit`, custom `axiom`, `opaque`, `unsafe`, `implemented_by`, `extern`, `set_option maxHeartbeats`, `set_option maxRecDepth`, or `native_decide` (Palomar Comparator checks `Solution.lean` against `Challenge.lean` in the submission pipeline).

**Coverage Summary:** **`5` of `5` (`100%`)** main results (`C01`–`C04` and `C06`) and **`9` of `9` (`100%`)** total compared claims (`C01`–`C09`) are proved `exact` unconditionally in pure Lean 4 kernel:
- Main upper bound `|S| ≤ 2k` for every popcount-`≤ 3` sum clique `S ⊆ [0, 2^k)` (`k ≥ 4`, `additive_popcount_three_kleitman`).
- Universal `2k` sharpness construction for all `k ≥ 4` (`sharpness_family`).
- Threshold sharpness at `k = 3` (`{0, ..., 7}`, size `8 > 6`, `cutoff_k3_exceeds_six`).
- Carry non-triviality at `k = 4`: existence of a size-`8` popcount-`≤ 3` sum clique in `[0, 2^4)` with an element of weight `3` (`carry_extremizer_k4`; the compared statement is existence-only, and `{0, 1, 2, 3, 4, 5, 7, 9}`, which contains `7`, is the implementation's proof witness).
- Base case `k = 4` (`pop3_clique_card_le_eight_of_lt_sixteen`), coupled unshifted and shifted popcount-`≤ 2` bipartite bounds (`pop2_biclique_card_le`, `pop2_shifted_biclique_card_le`), popcount-`≤ 2` clique bound (`pop2_clique_card_le`), and shifted popcount-`≤ 3` clique bound (`shifted_pop3_clique_card_le`).

**Authorship & Review Notice:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Prior-Work Attribution & Scope

This library formalizes an additive-carry analog of Kleitman's 1966 XOR diametric bound for binary popcount `≤ 3` under ordinary integer addition `a + b` (analogy only, not a reduction: for `k ≥ 5` the XOR and integer-addition conditions are incomparable). Related background literature (with per-source read depths) is credited in the top-level `README.md` and `formalization.yaml`: Kleitman (`doi:10.1016/S0021-9800(66)80027-3`), Mauduit–Rivat–Sárközy (`doi:10.4153/cjm-2016-007-2`, `doi:10.1007/s11139-017-9977-3`), Huang–Klurman–Pohoata (`arXiv:1812.05989`), Liao–Liu–Yan (`arXiv:2503.19239`), and Spiegelhofer–Wallner (`arXiv:1707.07945`). Open classification leads beyond `|S| ≤ 2k` (characterizing all extremal families for `k ≥ 5` and testing the conjectured `k + 4` cap when `S` contains an element of weight `≥ 3`) are neither assumed nor proved here.

## Module Structure

| Module | Role |
|---|---|
| `Challenge.lean` | Standalone Palomar specification exposing both tactic-free public definitions (`binWeight`, `IsPop3SumClique`) and all `9` compared theorem statements (`comparator.json`) |
| `Solution.lean` | Palomar Comparator solution re-exporting `AdditivePopcountKleitman` |
| `AdditivePopcountKleitman.lean` | Root module importing `Defs` and `Basic` |
| `AdditivePopcountKleitman/Defs.lean` | Tactic-free public definitions `binWeight` and `IsPop3SumClique` matching `Challenge.lean` verbatim |
| `AdditivePopcountKleitman/Basic.lean` | Self-contained pure-kernel proofs of all `9` compared theorems via binary-digit identities, parity splitting, weight-`≤ 1` rigidity, `[0, 8)` non-edge involutions, and coupled bipartite induction |
| `AdditivePopcountKleitman/Sanity.lean` | `11` public Sanity theorems (`2` affirmative + `2` negative definition tests covering both public definitions, plus `7` constructive hypothesis-satisfiability witnesses for all `7` binder-bearing compared theorems) |
| `AdditivePopcountKleitman/Verify.lean` | `#check @...` and `#print axioms ...` audit for all `11` public declarations across `Defs.lean` and `Basic.lean` |

## Verification

```bash
lake build
lake build AdditivePopcountKleitman.Sanity AdditivePopcountKleitman.Verify
lake env lean AdditivePopcountKleitman/Verify.lean
```
