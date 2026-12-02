# Canonical Claim Ledger (`markov-unicity`)

Verbatim mathematical statements extracted from `evidence/pod/charter.md` (§1, §1.1) and
`evidence/pod/theoretician/m1-report.md` (§1, §2.1–§2.3, §3) for pure-kernel Lean 4
formalization and Palomar Comparator alignment (`Challenge.lean` / `comparator.json`).
Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Standing Definitions and Registered Open Problem

> A **normalized Markov triple** is an ordered triple of integers $(x, y, z)$ with
> $1 \le x \le y \le z$ satisfying Markov's 1879 Diophantine equation:
> $$x^2 + y^2 + z^2 = 3 x y z.$$
> An integer appearing as the largest coordinate of a normalized Markov triple is a
> **Markov number** (equivalently, any integer appearing in a normalized Markov triple, by
> Vieta descent).

- Lean definitions: `MarkovUnicity.IsMarkovTriple`, `MarkovUnicity.IsMarkovNumber`,
  `MarkovUnicity.IsUniqueMarkov`, `MarkovUnicity.oddPart2`, `MarkovUnicity.IsCharRoot`.

> **Frobenius's Unicity Conjecture (1913):** Every Markov number $z$ is the
> maximum coordinate of **at most one** normalized Markov triple $(x, y, z)$.

- Registered open problem (`Challenge.lean` / `MarkovUnicity/Basic.lean`):
  `MarkovUnicity.FrobeniusMarkovUnicity` (`∀ z : ℕ, IsUniqueMarkov z`).
- Open status: Frobenius's full conjecture remains open as of 2026 (Silverman, *Notices of the AMS*
  73(5), May 2026, 367–375; `google-deepmind/formal-conjectures` `#7863` & `#7865`).
  Not proved in this package; used strictly as the registered open problem whose negation is
  equivalent (`MarkovUnicity.Sanity.markov_collision_conditional_receipt`) to the collision
  hypotheses of the three collision-obstruction theorems below.

---

## Main & Headline Mathematical Claims (6 Named Theorems — 41 Compared Lean Theorems)

### Claim Group 1 — Charter Lemma 1 (Cohn $\operatorname{SL}_2(\mathbb{Z})$ Tree, Characteristic Root, & Unique Reconstruction)

> **Lemma 1 (Self-Contained Cohn–Ping-Pong Equivalence):**
> 1. *Exact top-right entry:* Starting from $(L_0, R_0) = (A, B)$ with
>    $A = \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix}$ and
>    $B = \begin{pmatrix} 5 & 2 \\ 2 & 1 \end{pmatrix}$ in $\operatorname{SL}_2(\mathbb{Z})$,
>    the binary Cohn tree generates every normalized Markov triple with $z \ge 5$ with
>    $\operatorname{tr}(M) = 3 M_{01}$ and $M_{01} = z$ at every Cohn node.
> 2. *Characteristic root:* Writing $M = \begin{pmatrix} 3z - d & z \\ c & d \end{pmatrix}$,
>    $z < 2 d < 2 z$ for all $z \ge 5$; setting $u = z - d$ gives $0 < 2 u < z$,
>    $u^2 + 1 \equiv 0 \pmod z$, and $x \equiv u y \pmod z$ or $y \equiv u x \pmod z$,
>    uniquely determined by $(x, y, z)$.
> 3. *Injective Ping-Pong reconstruction:* Distinct Cohn tree paths produce distinct middle
>    matrices $M = L R$, and $(z, u)$ with $z \ge 5$ uniquely determines the normalized Markov
>    triple $(x, y, z)$.

- Compared Lean 4 theorems (all `exact`, pure kernel, unconditional):
  1. `MarkovUnicity.cohnFrom_inv`
  2. `MarkovUnicity.markov_exists_cohn`
  3. `MarkovUnicity.cohn_middle_injective`
  4. `MarkovUnicity.cohn_node_charRoot`
  5. `MarkovUnicity.markov_exists_charRoot`
  6. `MarkovUnicity.markov_charRoot_unique`
  7. `MarkovUnicity.markov_triple_unique_of_charRoot`

---

### Claim Group 2 — Charter Corollary 1 (Modular Invariants & Unconditional Prime-Power Unicity)

> **Corollary 1 (4-Line Proof of Unicity for $z = p^k$ and $z = 2 p^k$):**
> Every normalized Markov triple is pairwise coprime; every odd prime $p \mid x, y, z$ satisfies
> $p \equiv 1 \pmod 4$; every Markov number satisfies $z \equiv 1$ or $2 \pmod 4$; every even
> Markov number satisfies $z \equiv 2 \pmod{32}$; and every Markov number of the form $z = p^k$
> or $z = 2 p^k$ ($p$ prime, $k \ge 0$) is unconditionally unique.

- Compared Lean 4 theorems (all `exact`, pure kernel, unconditional):
  8. `MarkovUnicity.markov_pairwise_coprime`
  9. `MarkovUnicity.markov_odd_prime_dvd_mod_four`
  10. `MarkovUnicity.markov_number_mod_four`
  11. `MarkovUnicity.markov_number_even_mod_32`
  12. `MarkovUnicity.markov_unique_prime_pow`
  13. `MarkovUnicity.markov_unique_two_mul_prime_pow`

---

### Claim Group 3 — Theorem 1 (Self-Contained Mod-48 / Mod-96 Unitary Collision Bounds)

> **Theorem 1:** Suppose $z$ is a Markov number admitting two distinct normalized Markov triples
> $(x_1, y_1, z) \neq (x_2, y_2, z)$. Then $z \ge 5$, and writing $\tilde{z} = \operatorname{oddPart}_2(z)$
> with distinct characteristic roots $u_1 \neq u_2$ in $(0, z/2)$ and coprime unitary factors
> $R = \gcd(\tilde{z}, |u_1 - u_2|)$ and $S = \gcd(\tilde{z}, u_1 + u_2)$, we have
> $\tilde{z} = R S$, $\gcd(R, S) = 1$, $R > 1$, $S > 1$, both $R^4$ and $S^4$ satisfy the
> positive-parameter Vieta quadratic $F^4 = X^2 + 3 z r X + r^2$ ($X, r \ge 1$), and:
> 1. If $z$ is odd: $\min(R, S)^4 \ge 27 z + 82$ (sharpening to $\min(R, S)^4 \ge 72 z + 73$ for
>    $z \equiv 1, 5, 17, 37 \pmod{48}$, and $\min(R, S)^4 \ge 63 z + 58$ for
>    $z \equiv 25, 41 \pmod{48}$).
> 2. If $z$ is even: $z \equiv 2 \pmod{32}$, $z \equiv 2$ or $34 \pmod{96}$, $z = 2 R S$, and
>    $\min(R, S)^4 \ge 18 z + 13$.

- Compared Lean 4 theorems (all `exact`, pure kernel; collision hypotheses are
  `conditional-on-open-problem` bound to `¬ FrobeniusMarkovUnicity` via
  `MarkovUnicity.Sanity.markov_collision_conditional_receipt`):
  14. `MarkovUnicity.markov_collision_vieta_quadratic`
  15. `MarkovUnicity.theorem1_unitary_collision_bounds`

---

### Claim Group 4 — Corollary 1.1 (Parameterized Cofactor Unicity up to $2 \cdot 10^{75}$)

> **Corollary 1.1 (Self-Contained In-Repo Cofactor Unicity up to $2 \cdot 10^{75}$):**
> For any $Z_{\max}, C_{\max}$ with `MarkovUniqueUpTo Zmax` and $C_{\max}^4 < 27 Z_{\max} + 82$
> (resp. $C_{\max}^4 < 18 Z_{\max} + 13$), every odd Markov number $c p^k$ (resp. even $2 c p^k$)
> with prime $p$ and $1 \le c \le C_{\max}$ is unique. In particular, given the external
> exhaustive tree certificate `MarkovUniqueUpTo10Pow300` ($z \le 10^{300}$, $86{,}518$ triples
> certified collision-free in `evidence/pod/theoretician/m1_verify.py`), every odd Markov number
> $z = c p^k$ and every even Markov number $z = 2 c p^k$ ($p$ an odd prime, $k \ge 1$,
> $1 \le c \le 2 \cdot 10^{75}$) is unique.

- Compared Lean 4 theorems:
  16. `MarkovUnicity.cofactor_unicity_of_bound_odd` (`exact`, pure kernel, unconditional)
  17. `MarkovUnicity.cofactor_unicity_of_bound_even` (`exact`, pure kernel, unconditional)
  18. `MarkovUnicity.corollary1_1_odd` (`exact`, pure kernel, conditional on Ticket-52
      `external_compute_scale` hypothesis `MarkovUnicity.MarkovUniqueUpTo10Pow300`)
  19. `MarkovUnicity.corollary1_1_even` (`exact`, pure kernel, conditional on Ticket-52
      `external_compute_scale` hypothesis `MarkovUnicity.MarkovUniqueUpTo10Pow300`)

---

### Claim Group 5 — Theorem 2 (Companion-Width Obstruction & Zero-Search $3 z \mp 2 = 5 q^e$ Unicity)

> **Theorem 2:** Let $z \ge 13$ be a Markov number, and set $D_i = 3(y_i - x_i)$,
> $S_i = 3(x_i + y_i)$, and $m_i = 3 x_i y_i - z$ for any normalized Markov triple $(x_i, y_i, z)$.
> 1. $(3 z - 2)(3 m_i - 2) = D_i^2 + 4$ with $0 < 2 D_i < 3 z - 2$, and
>    $(3 z + 2)(3 m_i + 2) = S_i^2 + 4$ with $0 < 2 S_i < 3 z + 2$.
> 2. If two distinct normalized triples collide at $z$, then $z \ge 13$, $D_1 \neq D_2$,
>    $S_1 \neq S_2$, and for odd $z$ both $3 z - 2$ and $3 z + 2$ admit nontrivial coprime
>    unitary splits bounded by $D_1 + D_2$ and $S_1 + S_2$ respectively; for even $z$,
>    $z \ge 34$, $4 \mid (3 z - 2)$, $(3 z - 2)/4$ is odd, $2 \mid D_i$,
>    $140 (D_1 / 2 + D_2 / 2) < 99 z < 140 ((3 z - 2)/4)$, and $(3 z - 2)/4$ admits a nontrivial
>    coprime unitary split bounded by $(D_1 + D_2)/2$; and if $z \ge 459$ is non-Fibonacci,
>    non-Pell then $5 (S_1 + S_2) < 3 z + 2$.
> 3. **(Zero-Search Elementary Proof for $3 z \mp 2 = 5 q^e$):** Every triple $(x_i, y_i, z)$ at
>    a non-Fibonacci, non-Pell Markov number $z \ge 13$ ($k^2 + 4 \neq 5 z^2$, $k^2 + 1 \neq 2 z^2$)
>    satisfies $x_i \ge 5$, $14 y_i < z$ (and $17 y_i < z$ if $x_i \ge 6$), and for any two triples
>    at $z$, $7 (D_1 + D_2) < 3 z$ and $5 (D_1 + D_2) < 3 z - 2$. Consequently, any odd
>    non-Fibonacci, non-Pell Markov number $z$ is unconditionally unique with zero tree search
>    whenever $3 z - 2 = 5 q^e$ ($z \ge 13$) or $3 z + 2 = 5 q^e$ ($z \ge 459$) for any odd prime
>    $q$ and $e \ge 1$ (witnessed at $(29, 169, 14701)$, a non-Fibonacci, non-Pell unique
>    Markov number, with $3 \cdot 14701 + 2 = 5 \cdot 8821$ and $8821$ prime proved in
>    `Sanity.lean`, alongside triple-composite escapee witness $(13, 34, 1325)$).

- Compared Lean 4 theorems (all `exact`, pure kernel; `theorem2_2_companion_splits` is
  `conditional-on-open-problem` bound to `¬ FrobeniusMarkovUnicity`, all other 7 are
  unconditional):
  20. `MarkovUnicity.theorem2_1_companion_bounds`
  21. `MarkovUnicity.theorem2_2_companion_splits`
  22. `MarkovUnicity.nonFibNonPell_x_ge_five`
  23. `MarkovUnicity.theorem2_3_minus_width_bound`
  24. `MarkovUnicity.theorem2_3_unicity_three_z_sub_two_eq_five_prime_pow`
  25. `MarkovUnicity.theorem2_3_unicity_three_z_add_two_eq_five_prime_pow`
  26. `MarkovUnicity.witness_14701_theorem2_3`
  27. `MarkovUnicity.witness_1325_triple_escapee`

---

### Claim Group 6 — Theorem 3 (Generalized Markov Equations $x^2 + y^2 + z^2 = a x y z + b$ & Infinite Collision Families)

> **Theorem 3:** Under $(X, Y, Z) = (a x, a y, a z)$ ($a \neq 0$), $x^2 + y^2 + z^2 = a x y z + b$
> maps equivalently to $X^2 + Y^2 + Z^2 = X Y Z + a^2 b$, and strictly sum-reducing chains of
> positive coordinate Vieta flips preserve positive ordered solutions.
> 1. **Toric Critical Anchor ($D = 4$):** For $v_0 = 2, v_1 = 3, v_{n+2} = 3 v_{n+1} - v_n$ and
>    every $n \ge 5$, $z = v_n$ is the maximum of $\lfloor (n - 1) / 2 \rfloor$ distinct strictly
>    ordered solutions $(v_j, v_{n-j}, v_n)$ ($1 \le j \le \lfloor (n - 1)/2 \rfloor$) to
>    $x^2 + y^2 + z^2 = x y z + 4$, including the single-tree collision $(3, 47, 123)$ and
>    $(7, 18, 123)$ both descending to Vieta root $(2, 3, 3)$.
> 2. **Parabolic / Progressing-Tree Family ($a = 1, b = 4 + m^2$, $m \ge 1$; Single-Root at $b = 5$):** For
>    every $y \ge m + 3$, $z = y(y + m) - 2$ is shared by the two distinct strictly ordered
>    triples $(2, z - m, z)$ and $(y, y + m, z)$; at $m = 1$ ($b = 5$), both triples descend to
>    $(1, 2, 2)$, $(1, 2, 2)$ is the unique positive ordered Vieta root of
>    $x^2 + y^2 + z^2 = x y z + 5$, and every positive ordered solution descends to $(1, 2, 2)$.
> 3. **Classical-Coefficient $a = 3$ Infinite Primitive Collision Family, Hyperbolic ($b < 0$)
>    Single-Tree Collisions, & Middle-Flip Bridge:**
>    - For every $n \ge 1$ ($k = 6 n + 1$), $z_k = (k^4 + 2 k^3 + 3 k^2 + 2 k + 4) / 6 \in \mathbb{Z}$
>      is shared by two distinct primitive ($\gcd(x_i, y_i, z_k) = 1$) strictly ordered triples
>      $(1, k^2 + k + 2, z_k)$ and $(k, k + 1, z_k)$ on $x^2 + y^2 + z^2 = 3 x y z + b_k$ with
>      $b_k > 0$.
>    - Single-tree hyperbolic ($b < 0$) strictly ordered collisions at $a = 3$: at $b = -30$,
>      $(1, 128, 335)$ and $(7, 16, 335)$ descend to $(1, 5, 7)$; at $b = -132$, $(2, 133, 775)$
>      and $(7, 37, 775)$ descend to $(2, 5, 7)$; at $b = -3{,}118{,}494$,
>      $(331, 10{,}619, 10{,}544{,}656)$ and $(11, 319{,}829, 10{,}544{,}656)$ descend to
>      $(11, 304, 331)$.
>    - At $(a, b) = (1, 14)$, the top flip on $(1, 3, 4)$ is non-positive ($1 \cdot 1 \cdot 3 - 4 < 1$),
>      whereas the middle-coordinate Vieta flip descends directly to the Vieta root $(1, 1, 4)$.

- Compared Lean 4 theorems (all `exact`, pure kernel, unconditional):
  28. `MarkovUnicity.genMarkov_rescale_iff`
  29. `MarkovUnicity.vietaDescends_preserves`
  30. `MarkovUnicity.theorem3_1_chebyshev_multiplicity`
  31. `MarkovUnicity.theorem3_1_single_tree_123`
  32. `MarkovUnicity.theorem3_2_parabolic_family`
  33. `MarkovUnicity.theorem3_2_b5_single_root`
  34. `MarkovUnicity.theorem3_2_b5_unique_vieta_root`
  35. `MarkovUnicity.theorem3_2_b5_all_descend`
  36. `MarkovUnicity.theorem3_3_a3_infinite_primitive`
  37. `MarkovUnicity.theorem3_3_bA3_pos`
  38. `MarkovUnicity.theorem3_3_hyperbolic_b_neg30`
  39. `MarkovUnicity.theorem3_3_hyperbolic_b_neg132`
  40. `MarkovUnicity.theorem3_3_hyperbolic_b_neg3118494`
  41. `MarkovUnicity.theorem3_3_middle_flip_bridge_1_14`

---

## Non-Lean Computational Certificates (`BARRIERS.md`, `external_compute_scale`)

Two finite computational censuses from `evidence/pod/theoretician/m1-report.md` §3 lie outside
pure-kernel Lean 4 (`allow_native_decide: false`) due to kernel reduction scale and are verified
by audited zero-float Python scripts (`m1_verify.py`, independently cross-checked in
`verify_markov.py` and `blind_verify_markov.py`, deterministic `m1_receipt.json` SHA-256
`8962611f3ab09a93cda53eb8c2868c2f46ba984e15d3a7098dc1350f6840c28f`):

1. **Census 1 (`external_compute_scale`):** Exhaustive magnitude-complete Markov tree
   certification up to $z \le 10^{300}$ (`86,518` triples, reproducing Baragar's `18,906` count
   for $z < 10^{140}$; extended to `98,406` triples $\le 10^{320}$), Cohn-tree depth $D = 14$
   certification (`32,769` triples, largest $z$ having `3,337` bits / `1,005` decimal digits),
   depth-6 completeness gap at $z = 4181$, and the $5 \le z \le 10^{12}$ companion-escapee census
   (`150` triples, `60` escapees, `6` rescued by Theorem 2(3)).
2. **Census 2 (`external_compute_scale`):** Exhaustive finite $(a, b)$ generalized Markov
   phase-diagram grid censuses for $z \le 250$ under all 3 positive Vieta flips (`140` cells in
   $(1..5) \times (-12..15)$ and `306` cells in $(1..6) \times (-20..30)$) and depth-6 Gyoda
   $k$-Markov tree checks ($1 \le k \le 5$, `129` triples each, `0` collisions).
