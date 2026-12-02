# `MarkovUnicity` — Pure-Kernel Lean 4 Formalization for Partial Results on Frobenius's Markov Unicity Conjecture and Generalized Markov Equations

**Author:** Tyler B. Hughes  
**Provenance:** Generated and checked by AI systems.  
**Review status:** No human mathematician has yet refereed the proof.  
**Toolchain:** Lean `v4.35.0` with Mathlib (`lean/lean-toolchain`)  
**Palomar Comparator:** `41` compared theorems in `Challenge.lean` / `Solution.lean` / `comparator.json`, plus `MarkovUnicity/Sanity.lean` (non-vacuity witnesses, conditional-on-open-problem receipts, and affirmative/negative definition tests) and `MarkovUnicity/Verify.lean` (`167` of `167` public library declarations checked via `#check @...` and `#print axioms ...`; `0` `sorry`, `0` `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only).

---

## 1. Scope and Coverage (Exact Claim Denominators)

This library formalizes the algebraic, modular, companion-width, and generalized Markov theorems for Pod 19 (`markov-unicity`) from two companion documents in this repository:

- Stage `S0` Charter: `evidence/pod/charter.md`
- Stage `S1` Report: `evidence/pod/theoretician/m1-report.md`

Frobenius's full Markov Unicity Conjecture (1913) remains open (registered as `MarkovUnicity.FrobeniusMarkovUnicity`). The theorems in `lean/MarkovUnicity/` establish unconditional partial unicity results, necessary collision bounds (conditional on a hypothetical counterexample `¬ FrobeniusMarkovUnicity`), parameterized cofactor unicity (unconditional in `cofactor_unicity_of_bound_odd` / `cofactor_unicity_of_bound_even`, and conditional on the external compute-scale hypothesis `MarkovUniqueUpTo10Pow300` in `corollary1_1_odd` / `corollary1_1_even`), and generalized Markov non-uniqueness families, checked strictly by the Lean 4 kernel (`0` `sorry`, `0` `admit`, `0` custom `axiom`, `0` `opaque`, `0` `unsafe`, `0` `implemented_by`, `0` `extern`, `0` `partial`, `0` `macro`, `0` `elab`, `0` `native_decide`, `0` `set_option`).

**Headline claim coverage (exact denominators):**

- **Named mathematical theorems across `charter.md` and `m1-report.md` Section 2 (`6` named theorem groups):** `5 of 6` (`83%`) proved without external compute hypotheses in pure-kernel Lean 4 (`Charter Lemma 1`, `Charter Corollary 1`, `Theorem 1`, `Theorem 2`, `Theorem 3`; with the three collision-obstruction theorems `markov_collision_vieta_quadratic`, `theorem1_unitary_collision_bounds`, and `theorem2_2_companion_splits` conditional on a hypothetical collision `¬ FrobeniusMarkovUnicity`, bound via `Sanity.markov_collision_conditional_receipt`) · `1 of 6` (`17%`) split `Lean + Cert` (`Corollary 1.1`: the conditional implication from `MarkovUniqueUpTo10Pow300` to unicity for odd `c * p^k` and even `2 * c * p^k` with odd prime `p`, `k ≥ 1`, and `1 ≤ c ≤ 2 · 10^75` is proved in pure-kernel Lean 4; the exhaustive `z ≤ 10^300` tree certification of `86,518` triples lives in the deterministic zero-float Python certificate `evidence/pod/theoretician/m1_verify.py`).
- **All compared statements and computational censuses (`43` claims in `sources/claims.md`):** `41 of 43` claims exact in Lean (`38` witnessed or binder-free: `36` unconditional and `2` conditional on the Ticket-52 external compute-scale hypothesis `MarkovUniqueUpTo10Pow300`; plus `3` conditional on a counterexample to `MarkovUnicity.FrobeniusMarkovUnicity`) · `2 of 43` `unformalized` (`external_compute_scale`) computational censuses in `m1_verify.py` / `m1_receipt.json` (Census 1: dual Cohn-tree depth `D = 14` [`32,769` triples] & magnitude-complete `z ≤ 10^300` [`86,518` triples, reproducing Baragar's `18,906` count for `z < 10^140`; extended to `98,406` triples `≤ 10^320`] tree certifications, depth-6 completeness gap at `z = 4181`, and the `5 ≤ z ≤ 10^12` companion-escapee census [`60 / 150` escapees, `6 / 60` rescued]; Census 2: finite `(a, b)` phase-diagram grid censuses [`140` cells in `(1..5) × (-12..15)` and `306` cells in `(1..6) × (-20..30)` for `z ≤ 250`] and depth-6 Gyoda `k`-Markov tree checks [`1 ≤ k ≤ 5`, `129` triples each]).

---

## 2. File Inventory (`9` `.lean` files, `5,589` lines)

- `Challenge.lean` (`481` lines) — standalone Palomar specification exposing all `41` compared theorems (and registered open problem `FrobeniusMarkovUnicity`).
- `Solution.lean` (`17` lines) — Palomar solution module re-exporting `MarkovUnicity`.
- `MarkovUnicity.lean` (`11` lines) — root barrel module importing `Basic`, `UnitaryBounds`, `CompanionWidth`, and `GeneralizedMarkov`.
- `MarkovUnicity/Basic.lean` (`1,550` lines) — `73` public declarations (`3` private helpers): foundation, Charter Lemma 1, Charter Corollary 1, and `FrobeniusMarkovUnicity`.
- `MarkovUnicity/UnitaryBounds.lean` (`1,120` lines) — `24` public declarations (`13` private helpers): Theorem 1 (including unified `theorem1_unitary_collision_bounds`), `MarkovUniqueUpTo10Pow300`, and parameterized Corollary 1.1.
- `MarkovUnicity/CompanionWidth.lean` (`790` lines) — `29` public declarations (`3` private helpers): Theorem 2 (including unified `theorem2_2_companion_splits`) and concrete witnesses `14701`, `1325`.
- `MarkovUnicity/GeneralizedMarkov.lean` (`714` lines) — `41` public declarations (`2` private helpers): Theorem 3 (including `theorem3_2_b5_all_descend` and `theorem3_3_bA3_pos`).
- `MarkovUnicity/Sanity.lean` (`546` lines) — `90` theorems: non-vacuity witnesses, `L ↔ ¬ FrobeniusMarkovUnicity` conditional receipts, and affirmative/negative definition tests for `29` of `31` public `def`/`structure` declarations in `Challenge.lean` (all except the registered open problem `FrobeniusMarkovUnicity` and the cited external hypothesis `MarkovUniqueUpTo10Pow300`).
- `MarkovUnicity/Verify.lean` (`360` lines) — `#check @...` and `#print axioms ...` over all `167 / 167` public library declarations.
- `sources/claims.md` & `BARRIERS.md` — canonical claim ledger and honest barrier record.

---

## 3. Formalized Theorems by Module (`167 / 167` Public Library Declarations)

### 3.1 `MarkovUnicity/Basic.lean` (Foundation, Charter Lemma 1, & Charter Corollary 1 — `73` declarations)

- **Core predicates, registered open problem, & descent:** `IsMarkovTriple`, `IsMarkovNumber`, `IsUniqueMarkov`, `FrobeniusMarkovUnicity` (registered open problem, neither assumed nor proved), `oddPart2`, `IsCharRoot`, `markov_pos`, exact characterization of small values (`markov_eq_one_iff`, `markov_eq_two_iff`, `markov_not_three`, `markov_not_four`, `markov_eq_five_iff`, `markov_ge_five_of_gt_two`), degenerate cases (`markov_eq_xy_cases`, `markov_eq_yz_cases`), strict ordering for `z ≥ 5` (`markov_strict_of_ge_five`), and Vieta descent (`markov_vieta_descend`, `markov_y_ge_five_of_gt_five`).
- **Modular & coprimality invariants:** `markov_pairwise_coprime`, `markov_not_dvd_three`, `markov_number_not_dvd_three`, `markov_not_dvd_four`, `markov_number_not_dvd_four`, `markov_odd_prime_dvd_mod_four` (`p ≡ 1 (mod 4)` via `ZMod.exists_sq_eq_neg_one_iff`), `markov_coord_mod_four`, `markov_number_mod_four`, `markov_even_xy_mod_four`, the 3-line elementary proof of `z ≡ 2 (mod 32)` for even Markov numbers (`markov_even_mod_32`, `markov_number_even_mod_32`), and `oddPart2_odd_and_mul`.
- **Charter Lemma 1 (Cohn–Ping-Pong equivalence):** `Mat2` (`Mat2.mul`, `Mat2.tr`, `Mat2.IsSL2`, `Mat2.one`, `Mat2.cohnA`, `Mat2.cohnB`, `Mat2.mul_assoc`, `Mat2.mul_one`, `Mat2.one_mul`, `Mat2.isSL2_mul`), Ping-Pong word injectivity (`evalWord`, `evalWord_append`, `evalWord_nonempty_pos`, `evalWord_injective`), Stern–Brocot path uniqueness (`sbFrom`, `sbMid`, `sbMid_sbFrom_bounds`, `sbMid_sbFrom_injective`, `abelianize`, `abelianize_append`, `abelianize_wordFrom`), Cohn tree surjectivity and invariants (`cohnFrom`, `wordFrom`, `cohnFrom_append`, `evalWord_wordFrom`, `CohnInv`, `cohnInv_base`, `cohn_middle_relations`, `cohnInv_left`, `cohnInv_right`, `cohnFrom_inv`, `markov_exists_cohn`, `cohn_middle_injective`, `cohn_node_charRoot`), characteristic-root existence and uniqueness (`markov_exists_charRoot`, `markov_charRoot_unique`), and `markov_triple_unique_of_charRoot`.
- **Unitary splitting & Charter Corollary 1 (unconditional prime-power unicity):** `dvd_gcd_mul_gcd_of_dvd_mul`, `markov_collision_unitary_split`, `no_nontrivial_coprime_split_prime_pow`, `markov_unique_prime_pow` (`p^k`), and `markov_unique_two_mul_prime_pow` (`2 * p^k`).

### 3.2 `MarkovUnicity/UnitaryBounds.lean` (Theorem 1 & Parameterized Corollary 1.1 — `24` declarations)

- **Hensel lift, `S^2` congruences, & `ℤ[ω]` norm equation (collision-conditional):** `omegaNorm`, `omegaNorm_mul`, `markov_hensel_quad`, `exists_markov_ordered_charRoot`, `collision_sq_congruences` (`S^2 ∣ a₁ b₂ + a₂ b₁ - 3 z b₁ b₂` and `S^2 ∣ a₁ a₂ - b₁ b₂`), `collision_reduced_norm` (incorporating `4 ∣ P, Q` for even `z`, non-vanishing, and `¬ (R^2 ∣ U ∧ R^2 ∣ W)`), `omegaNorm_vieta_descent`, and `markov_collision_vieta_quadratic` (`R^4 = X₁^2 + 3 z r₁ X₁ + r₁^2` and `S^4 = X₂^2 + 3 z r₂ X₂ + r₂^2` with positive parameters).
- **Mod-48 / Mod-96 sharpening (Theorem 1, conditional on a hypothetical collision):** `pow_four_mod_48_of_coprime_six`, `markov_odd_mod_48_admissible`, `markov_even_mod_96_admissible`, kernel-decidable finite check `checkMod48Range` over `{1, ..., 29}^2`, `mod48_quad_lower_bound`, `theorem1_odd_residue_72_73` (`min(R, S)^4 ≥ 72 z + 73` for `z ≡ 1, 5, 17, 37 (mod 48)`), `theorem1_odd_residue_63_58` (`min(R, S)^4 ≥ 63 z + 58` for `z ≡ 25, 41 (mod 48)`), `theorem1_odd_unitary_bound` (`min(R, S)^4 ≥ 27 z + 82` for all odd collisions), `theorem1_even_unitary_bound` (`z ≡ 2 (mod 32)`, `z % 96 ∈ {2, 34}`, and `min(R, S)^4 ≥ 18 z + 13` for all even collisions), and unified `theorem1_unitary_collision_bounds`.
- **Parameterized Corollary 1.1 (`Lean + Cert`):** `MarkovUniqueUpTo`, `MarkovUniqueUpTo10Pow300` (Ticket-52 external compute-scale hypothesis), `cofactor_unicity_of_bound_odd`, `cofactor_unicity_of_bound_even` (unconditional parameterized implications), and `corollary1_1_odd`, `corollary1_1_even` (proving in Lean that `MarkovUniqueUpTo10Pow300` implies unicity for all odd `c * p^k` and even `2 * c * p^k` with odd prime `p`, `k ≥ 1`, and `1 ≤ c ≤ 2 · 10^75`; the exhaustive `z ≤ 10^300` tree certification of `86,518` triples is external in `m1_verify.py`).

### 3.3 `MarkovUnicity/CompanionWidth.lean` (Theorem 2 — Companion-Width Obstruction & Zero-Search Unicity — `29` declarations)

- **Theorem 2(1) (companion identities & slope bounds, unconditional):** `companionM`, `companionD`, `companionS`, `IsNonFibNonPell`, `isNonFibNonPell_iff_not_isSquare`, `markov_y_unique_of_x_z`, `companion_identities`, `markov_slope_x_eq_1` (`5 y < 2 z`), `markov_slope_x_eq_2` (`5 y < z`), `markov_z_gt_15_mul_x`, `markov_slope_x_ge_5` (`14 y < z`), `markov_slope_x_ge_6` (`17 y < z`), `markov_slope_x_ge_15` (`45 y < 2 z`), `markov_x_cases`, and `theorem2_1_companion_bounds`.
- **Theorem 2(2) (companion unitary splits & even-`z` sum bridge, conditional on a hypothetical collision):** `companionD_ne_of_collision`, `companionS_ne_of_collision`, `theorem2_2_even_sum_bridge` (`140 * (D₁/2 + D₂/2) < 99 * z < 140 * ((3 z - 2)/4)` for even `z ≥ 34`), `theorem2_2_odd_minus_split`, `theorem2_2_even_minus_split`, `theorem2_2_odd_plus_split`, and unified `theorem2_2_companion_splits`.
- **Theorem 2(3) (zero-search elementary proof for `3 z ∓ 2 = 5 q^e`, unconditional):** `nonFibNonPell_x_ge_five`, `theorem2_3_minus_width_bound` (`7 * (D₁ + D₂) < 3 * z` and `5 * (D₁ + D₂) < 3 * z - 2` for `z ≥ 13`), `theorem2_3_plus_width_bound` (`5 * (S₁ + S₂) < 3 * z + 2` across all five admissible band pairs for `z ≥ 459`), `theorem2_3_unicity_three_z_sub_two_eq_five_prime_pow`, `theorem2_3_unicity_three_z_add_two_eq_five_prime_pow`, plus non-vacuity and obstruction witnesses `witness_14701_theorem2_3` and `witness_1325_triple_escapee`.

### 3.4 `MarkovUnicity/GeneralizedMarkov.lean` (Theorem 3 — Unconditional — `41` declarations)

- **Rescaling & 3-coordinate Vieta flips:** `IsGenMarkov`, `IsPosOrderedGenMarkov`, `IsStrictGenMarkov`, `genMarkov_rescale_iff` (`D = a^2 * b`), `genMarkov_flip_x`, `genMarkov_flip_y`, `genMarkov_flip_z`, `sortTriple` (`sortTriple_ordered`, `sortTriple_sum`, `sortTriple_pos`, `sortTriple_genMarkov`, `sortTriple_of_le`, `sortTriple_rot_right`), `VietaFlipStep`, `VietaDescendStep`, `VietaDescends`, `IsVietaRoot`, `vietaDescendStep_preserves`, and `vietaDescends_preserves`.
- **Theorem 3(1) (`D = 4` toric critical anchor):** `chebV` (`v_0 = 2, v_1 = 3, v_{n+2} = 3 v_{n+1} - v_n`), `chebV_ge_two_and_lt_succ`, `chebV_strictMono`, `chebV_mul`, `chebV_genMarkov`, `theorem3_1_chebyshev_strict`, `theorem3_1_chebyshev_multiplicity` (`⌊(n - 1) / 2⌋` distinct strictly ordered solutions sharing `v_n` for every `n ≥ 5`), and `theorem3_1_single_tree_123` (`(3, 47, 123)` and `(7, 18, 123)` descending to Vieta root `(2, 3, 3)`).
- **Theorem 3(2) (`a = 1, b = 4 + m^2` progressing-tree family; unique global Vieta root at `b = 5`):** `theorem3_2_parabolic_family`, `theorem3_2_b5_single_root` (both colliding triples descend to `(1, 2, 2)` for all `y ≥ 4`), `theorem3_2_b5_unique_vieta_root` (`(1, 2, 2)` is the unique positive ordered Vieta root of `x^2 + y^2 + z^2 = x y z + 5`), and `theorem3_2_b5_all_descend` (every positive ordered solution of `x^2 + y^2 + z^2 = x y z + 5` descends to `(1, 2, 2)`).
- **Theorem 3(3) (`a = 3` infinite primitive family, hyperbolic `b < 0` single-tree witnesses, & `(1, 14)` bridge):** `zA3`, `bA3`, `zA3_six_mul`, `theorem3_3_a3_infinite_primitive` (`k = 6 n + 1`, `n ≥ 1`), `theorem3_3_bA3_pos` (`0 < bA3 n` for all `n ≥ 1`), `theorem3_3_hyperbolic_b_neg30` (`(1, 128, 335)` and `(7, 16, 335) -> (1, 5, 7)`), `theorem3_3_hyperbolic_b_neg132` (`(2, 133, 775)` and `(7, 37, 775) -> (2, 5, 7)`), `theorem3_3_hyperbolic_b_neg3118494` (`(331, 10619, 10544656)` and `(11, 319829, 10544656) -> (11, 304, 331)`), and `theorem3_3_middle_flip_bridge_1_14` (`(1, 3, 4) -> (1, 1, 4)` via middle-coordinate flip at `(1, 14)` where the top-coordinate flip is non-positive).

---

## 4. Prior Work and Mathematical Context

Prior-work attribution follows `evidence/pod/theoretician/prior-work-search-1.md` (references noted as `[to check]` where only abstracts/summaries were inspected in the prior-work log rather than full papers):

- **Frobenius (1913):** formulated the Markov unicity conjecture (`[to check]`).
- **Baragar (1996):** proved companion prime-power unicity criteria for `3 z ± 2` and conducted the peer-reviewed tree verification `z < 10^140` (`18,906` triples) (`[to check]`).
- **Button (2001):** proved prime-power unicity for `p^k, 2 p^k` and unitary collision bounds `R^4 > z` via quadratic ideal classes, yielding cofactor unicity `1 ≤ c ≤ 10^35` coupled with `z < 10^140` (`[to check]`).
- **Zhang (2007):** established `z ≡ 2 (mod 32)` for even Markov numbers and zero-search companion unicity when `3 z ± 2 ∈ {p^n, 4 p^n, 8 p^n}` (`[to check]`).
- **Srinivasan (2009):** analyzed ambiguous-form determinant splitting for Markov numbers (`[to check]`).
- **Chen & Chen (2013):** proved unconditional companion cofactor unicity for `3 z ± 2 = k p^ℓ` (`1 ≤ k ≤ 10^10`) coupled with Baragar's `z < 10^140` computation (`[to check]`). Consequently, small cofactors such as `k = 5` were already known unconditionally via finite tree search; `Theorem 2(3)` in `CompanionWidth.lean` provides a purely algebraic zero-search elementary proof for `3 z ∓ 2 = 5 q^e`.
- **McGinn (2015)** and **O'Sullivan (`arXiv:2609.14149v1`, 2026):** analyzed generalized Markov equations `X^2 + Y^2 + Z^2 - X Y Z = D`, including the `D = 4` Chebyshev `2 T_n(x/2)` parametrization and rational/hyperbolic non-uniqueness (`[to check]`).
- **Gyoda & Maruyama (`arXiv:2312.07329`):** established prime-power unicity for `k`-generalized Markov numbers (`[to check]`).
- **Heffern (Zenodo `24091908`, 2026, unrefereed preprint):** derived sharper elementary hand unitary bounds `99 z + 66` (odd) and `216 z + 144` (even) alongside computer-certified bounds (`[to check]`).

---

## 5. Exact Reproduction Commands

From `findings/markov-unicity/lean/` (in a Lean 4 `v4.35.0` + Mathlib build environment):

```bash
lake build MarkovUnicity MarkovUnicity.Verify MarkovUnicity.Sanity Solution
ourotrix check-lean -d . -t MarkovUnicity -p Challenge.lean -r sources/claims.md -f -o MarkovUnicity/receipt.json
```

The second command verifies `167 / 167` public library declarations (`allow_native_decide: false`, standard axioms `{propext, Classical.choice, Quot.sound}` only), all `41 / 41` Palomar Comparator theorems against `Challenge.lean`, all `90` `Sanity.lean` tests/witnesses/receipts, and the Phase-2 statement-fidelity manifest (`fidelity.json`, `backtranslation.json`, `audit.md`). The prior `161`-declaration baseline (`deepcollatz`, `98dd0747c`) had `axioms_stdout_sha256: fbb7c2daf764a2124927b0fd3994ecdad4200455af63a1cbd88906fc75a92a43`; Pass-2 cloud verification seals the updated `167`-declaration `receipt.json`.
