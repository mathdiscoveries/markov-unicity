# Formalization Scope and Irreducible Barriers (`markov-unicity`)

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Every algebraic, modular, companion-width, and generalized Markov theorem claimed in
`evidence/pod/charter.md` (§1.1) and `evidence/pod/theoretician/m1-report.md` (§2) is
completely proved in pure-kernel Lean 4 (`0` `sorry`, `0` `admit`, `0` `native_decide`,
standard axioms `{propext, Classical.choice, Quot.sound}` only) and exposed in
`Challenge.lean` / `comparator.json` (`41` compared theorems covering all `6` named
mathematical theorem groups).

The items below are the **only** results or hypotheses remaining outside pure-kernel Lean 4,
each classified under an irreducible barrier class:

---

## 1. `registered_open_problem`: Frobenius's Markov Unicity Conjecture (1913)

- **Lean declaration:** `MarkovUnicity.FrobeniusMarkovUnicity` (`∀ z : ℕ, IsUniqueMarkov z`).
- **Status:** Open as of 2026 (Frobenius 1913; Silverman, *Notices of the AMS* 73(5), May 2026,
  367–375; `google-deepmind/formal-conjectures` `#7863` & `#7865`).
- **Role in this package:** Neither `FrobeniusMarkovUnicity` nor `¬ FrobeniusMarkovUnicity` is
  asserted or proved. Three compared collision-obstruction theorems assume a hypothetical Markov
  collision `(x₁, y₁, z) ≠ (x₂, y₂, z)`:
  - `MarkovUnicity.markov_collision_vieta_quadratic`
  - `MarkovUnicity.theorem1_unitary_collision_bounds`
  - `MarkovUnicity.theorem2_2_companion_splits`
- **Kernel receipt:** `MarkovUnicity.Sanity.markov_collision_conditional_receipt` proves in the
  Lean 4 kernel that the canonical non-vacuity proposition of all three collision theorems is
  logically equivalent (`↔`) to `¬ FrobeniusMarkovUnicity`.

---

## 2. `external_compute_scale`: Exhaustive Tree Certification `MarkovUniqueUpTo10Pow300` (`Corollary 1.1`)

- **Lean declaration (Ticket-52 cited hypothesis):** `MarkovUnicity.MarkovUniqueUpTo10Pow300`
  (`∀ z : ℕ, z ≤ 10 ^ 300 → IsUniqueMarkov z`), taken as an explicit hypothesis by
  `MarkovUnicity.corollary1_1_odd` and `MarkovUnicity.corollary1_1_even` (while the general
  parameterized theorems `MarkovUnicity.cofactor_unicity_of_bound_odd` and
  `MarkovUnicity.cofactor_unicity_of_bound_even` are 100% unconditional in pure-kernel Lean 4
  with constructive non-vacuity witnesses at `Zmax = 5`).
- **External verification:** Certified with zero floating-point arithmetic in
  `evidence/pod/theoretician/m1_verify.py` (`86,518` normalized Markov triples with
  `z ≤ 10^300`, reproducing Baragar's `18,906` count for `z < 10^140`; independently replicated
  by zero-shared-code scripts `verify_markov.py` and `blind_verify_markov.py`, deterministic
  `m1_receipt.json` SHA-256 `8962611f3ab09a93cda53eb8c2868c2f46ba984e15d3a7098dc1350f6840c28f`;
  also extended to `98,406` triples `≤ 10^320`).
- **Why irreducible in pure-kernel Lean 4 (`allow_native_decide: false`):** Evaluating an
  exhaustive magnitude-complete enumeration, sorting, and pairwise-distinctness proof across
  `86,518` integers up to `10^300` (~`1,000`-bit arithmetic with `~10^5` multiplications and
  Vieta tree completeness checks) inside Lean 4's kernel reducer without compiler trust
  (`native_decide`) lies outside practical kernel-reduction scale (whereas the external
  zero-float Python certificate executes in under a second).

---

## 3. `external_compute_scale`: Depth-14 Cohn Tree Enumeration (`m1-report.md` §3)

- **Depth-14 Cohn tree:** `32,767`-node / `32,769`-triple binary Cohn tree enumeration reaching
  `3,337`-bit (`1,005`-digit) Markov numbers with `0` collisions.
- Pure-kernel Lean 4 proves the underlying Cohn-tree structural invariants (`cohnFrom_inv`,
  `markov_exists_cohn`, `cohn_middle_injective`), while evaluating `32,767` multi-thousand-bit
  matrix products and sorting/deduplicating `32,769` `3,337`-bit integers inside Lean 4's kernel
  reducer without `native_decide` is an irreducible `external_compute_scale` barrier.

---

## 4. External Descriptive Diagnostics (Not Classified as Irreducible `external_compute_scale` Barriers)

The following small finite descriptive tables in `m1-report.md` §3 were run externally in Python
as supporting diagnostics rather than formalized in Lean 4, and are explicitly **not** claimed as
irreducible `external_compute_scale` barriers:

1. **Depth-6 tree checks:** The depth-6 Cohn completeness gap at `z = 4181` and the Gyoda depth-6
   `k`-Markov tree checks (`1 ≤ k ≤ 5`, `127`-node / `129`-triple trees, `0` collisions).
2. **`5 ≤ z ≤ 10^12` triple-escapee partition:** `150` normalized triples (`60` escapees, `6`
   rescued by Theorem 2(3)); Lean proves concrete witnesses (`witness_1325_triple_escapee`,
   `witness_14701_theorem2_3`) and all general Theorem 2(3) unicity theorems.
3. **Generalized Markov `(a, b)` phase-diagram grids (`1 ≤ x ≤ y ≤ z ≤ 250`):** `140` cells in
   `(1..5) × (-12..15)` and `306` cells in `(1..6) × (-20..30)` (only `5,031` admissible
   `(a, x, y)` candidates under `a x y ≤ 770` with 3-coordinate positive Vieta-flip BFS
   classification). Pure-kernel Lean 4 proves all general algebraic, rescaling, Vieta-invariance,
   infinite collision-family, unique-root, universal-descent, hyperbolic single-tree, and
   middle-flip bridge theorems (`Theorem 3` — `14` compared theorems).
