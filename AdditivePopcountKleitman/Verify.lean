/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import AdditivePopcountKleitman

/-!
# Implementation Axiom Audit for `AdditivePopcountKleitman`

Audits all 11 public declarations across `AdditivePopcountKleitman.Defs` (2 definitions)
and `AdditivePopcountKleitman.Basic` (9 compared theorems declared in `Challenge.lean`)
via `#check` and `#print axioms`.
Generated and checked by AI systems.
-/

#check @AdditivePopcountKleitman.binWeight
#print axioms AdditivePopcountKleitman.binWeight
#check @AdditivePopcountKleitman.IsPop3SumClique
#print axioms AdditivePopcountKleitman.IsPop3SumClique

#check @AdditivePopcountKleitman.additive_popcount_three_kleitman
#print axioms AdditivePopcountKleitman.additive_popcount_three_kleitman
#check @AdditivePopcountKleitman.sharpness_family
#print axioms AdditivePopcountKleitman.sharpness_family
#check @AdditivePopcountKleitman.cutoff_k3_exceeds_six
#print axioms AdditivePopcountKleitman.cutoff_k3_exceeds_six
#check @AdditivePopcountKleitman.carry_extremizer_k4
#print axioms AdditivePopcountKleitman.carry_extremizer_k4
#check @AdditivePopcountKleitman.pop3_clique_card_le_eight_of_lt_sixteen
#print axioms AdditivePopcountKleitman.pop3_clique_card_le_eight_of_lt_sixteen
#check @AdditivePopcountKleitman.pop2_biclique_card_le
#print axioms AdditivePopcountKleitman.pop2_biclique_card_le
#check @AdditivePopcountKleitman.pop2_shifted_biclique_card_le
#print axioms AdditivePopcountKleitman.pop2_shifted_biclique_card_le
#check @AdditivePopcountKleitman.pop2_clique_card_le
#print axioms AdditivePopcountKleitman.pop2_clique_card_le
#check @AdditivePopcountKleitman.shifted_pop3_clique_card_le
#print axioms AdditivePopcountKleitman.shifted_pop3_clique_card_le
