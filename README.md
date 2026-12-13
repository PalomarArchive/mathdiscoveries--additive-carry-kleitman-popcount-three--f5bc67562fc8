# Sharp 2k Bound for Binary Popcount-<= 3 Sum Cliques in [0, 2^k)

Lean 4 + Mathlib formalization packaged for the Palomar Registry.

- **Author / Maintainer:** Tyler B. Hughes
- **Companion page:** https://mathdiscoveries.org/results/additive-carry-kleitman-popcount-three
- **Repository:** https://github.com/mathdiscoveries/additive-carry-kleitman-popcount-three
- **License:** Apache-2.0

## Build and Check

`lake build` builds the default targets (`AdditivePopcountKleitman`, `Challenge`, and `Solution`). To run the full advertised test and axiom audit suite (`Sanity.lean` and `Verify.lean`) and inspect the Palomar comparator configuration (`Challenge.lean`, `Solution.lean`, `comparator.json`), run:

```bash
lake build
lake build AdditivePopcountKleitman.Sanity AdditivePopcountKleitman.Verify
lake env lean AdditivePopcountKleitman/Verify.lean
```

Independent Palomar Comparator verification against `comparator.json` (`Challenge` vs `Solution`) runs in the Palomar submission pipeline once submitted; locally, if the upstream `comparator` binary is installed on `PATH`, run `lake env comparator comparator.json` after the three `lake` commands above.

## Prior Work and Antecedents

Neither the additive-carry popcount-`<= 3` sum-clique bound `|S| <= 2k` (`k >= 4`) nor the coupled popcount-`<= 2` bipartite cross-sum induction was found in the literature searches logged for this finding in the companion archive. Related background works (initially screened at abstract level during discovery, with open-access primary PDFs subsequently read during paper drafting) are credited below:

- **Daniel J. Kleitman**, *"On a combinatorial conjecture of Erdős"* (`doi:10.1016/S0021-9800(66)80027-3`, J. Combinatorial Theory 1(2) (1966), 209–214, Zbl 0148.01105) — Classical diametric theorem for subsets of the binary hypercube under XOR Hamming distance (Crossref metadata verified; theorem statement checked as stated in Huang–Klurman–Pohoata 2018 Theorem 1.1 and Liao–Liu–Yan 2025 Theorem 1.1; 1966 Elsevier journal full text paywalled, unread).
- **Christian Mauduit, Joël Rivat, and András Sárközy**, *"On the digits of sumsets"* (`doi:10.4153/CJM-2016-007-2`, Canad. J. Math. 69(3) (2017), 595–612, Zbl 1439.11028) — Contextual background (primary CJM publisher PDF read: Abstract, Section 1, Theorem A, Conjecture 1.1): studies pairs `(a, b)` in dense subsets `A, B` of `{1, ..., N}` with fixed binary digit sum `s_2(a + b)` in the asymptotic regime, rather than exact `O(log N)` cliques with uniform pairwise bound `s_2(a + b) <= 3`.
- **Christian Mauduit, Joël Rivat, and András Sárközy**, *"On the distribution of the sum of digits of sums a+b"* (`doi:10.1007/s11139-017-9977-3`, Ramanujan J. 49(1) (2019), 55–73, Zbl 1472.11047) — Contextual background (Crossref/zbMATH metadata and abstract verified; paywalled Springer journal full text unread): establishes a Gaussian central limit theorem for `s_2(a + b)` over dense subsets `A, B` of `{1, ..., N}`, distinct from sparse cliques bounded by `s_2(a + b) <= 3`.
- **Hao Huang, Oleksiy Klurman, and Cosmin Pohoata**, *"On subsets of the hypercube with prescribed Hamming distances"* (`arXiv:1812.05989v1`, 2018) — Contextual background (primary arXiv PDF read: Abstract, Section 1, Theorems 1.1–1.2): algebraic proof and extensions of Kleitman's 1966 diametric theorem for bitwise XOR Hamming distance `w_2(a XOR b)` in `{0, 1}^n`; by contrast, replacing XOR with integer addition `a + b` introduces binary carries that break metricity, `F_2`-translation invariance, and bit-permutation symmetry.
- **J. Liao, H. Liu, and G. Yan**, *"Isodiametric inequality for vector spaces"* (`arXiv:2503.19239v1`, 2025) — Contextual background (primary arXiv PDF read: Abstract, Section 1, Theorems 1.1–1.2): proves a `q`-analog of Kleitman's diametric theorem over vector spaces, without an integer-addition binary-carry constraint.
- **Lukas Spiegelhofer and Michael Wallner**, *"The Tu--Deng Conjecture holds almost surely"* (`doi:10.37236/7178`, Electron. J. Combin. 26(1) (2019), #P1.28; `arXiv:1707.07945v2`, 22 pp.) — Contextual background (published EJC metadata verified and primary arXiv PDF read: Abstract, Section 1, Conjectures TD and C, main theorem statement): studies binary weights of modular sums `a + b mod (2^k - 1)` connected to the Cusick and Tu-Deng conjectures, distinct from pairwise `w_2(a + b) <= 3` sum cliques.

## Provenance and Review Status

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review take place in the Palomar submission pipeline after this package is submitted.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
