/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Palomar Challenge: Partial Results on Frobenius's Markov Unicity Conjecture and Generalized Markov Equations

Standalone specification and Palomar Comparator target (`comparator.json`) for
`MarkovUnicity`. Contains exact definitions and the 41 compared theorem statements
(Charter Lemma 1, Charter Corollary 1, Theorem 1, Corollary 1.1, Theorem 2, and
Theorem 3) with `sorry` proofs; `Solution.lean` re-exports the complete pure-kernel
proofs from `MarkovUnicity` (`0` `sorry`, `0` `native_decide`, standard axioms only).
Generated and checked by AI systems.
-/

@[expose] public section

namespace MarkovUnicity

/-! ## 1. Core Markov Definitions & Registered Open Problem -/

/-- A normalized Markov triple `(x, y, z)` satisfies `0 < x ≤ y ≤ z` and
`x^2 + y^2 + z^2 = 3 * x * y * z`. -/
def IsMarkovTriple (x y z : ℕ) : Prop :=
  0 < x ∧ x ≤ y ∧ y ≤ z ∧ x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z

/-- A Markov number is the largest coordinate of some normalized Markov triple. -/
def IsMarkovNumber (z : ℕ) : Prop :=
  ∃ x y : ℕ, IsMarkovTriple x y z

/-- Unicity at a Markov number `z`: at most one normalized Markov triple has maximum `z`. -/
def IsUniqueMarkov (z : ℕ) : Prop :=
  ∀ x₁ y₁ x₂ y₂ : ℕ, IsMarkovTriple x₁ y₁ z → IsMarkovTriple x₂ y₂ z → x₁ = x₂ ∧ y₁ = y₂

/-- **Frobenius's Markov Unicity Conjecture (1913):** Every Markov number `z` is
the maximum coordinate of at most one normalized Markov triple `(x, y, z)`.
Registered open problem (Frobenius 1913; Silverman, *Notices AMS* May 2026). -/
def FrobeniusMarkovUnicity : Prop :=
  ∀ z : ℕ, IsUniqueMarkov z

/-- Odd part after removing a single factor of `2` (for Markov numbers `4 ∤ z`,
this is the full odd part `z̃`). -/
def oddPart2 (z : ℕ) : ℕ :=
  if z % 2 = 0 then z / 2 else z

/-- Characteristic root `u ∈ (0, z/2)` of a normalized Markov triple `(x, y, z)`:
`u^2 + 1 ≡ 0 [MOD z]` and `x ≡ u * y [MOD z]` or `y ≡ u * x [MOD z]`. -/
def IsCharRoot (x y z u : ℕ) : Prop :=
  0 < 2 * u ∧ 2 * u < z ∧ u ^ 2 + 1 ≡ 0 [MOD z] ∧ (x ≡ u * y [MOD z] ∨ y ≡ u * x [MOD z])

/-! ## 2. Cohn `SL₂(ℤ)` Matrix Tree Definitions -/

/-- A `2 × 2` matrix with nonnegative integer entries `[[a, b], [c, d]]`. -/
structure Mat2 where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
deriving DecidableEq

/-- Multiplication of `2 × 2` matrices over `ℕ`. -/
def Mat2.mul (M N : Mat2) : Mat2 :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩

/-- Trace of a `2 × 2` matrix. -/
def Mat2.tr (M : Mat2) : ℕ := M.a + M.d

/-- Determinant-one predicate `a * d = b * c + 1` (subtraction-free over `ℕ`). -/
def Mat2.IsSL2 (M : Mat2) : Prop := M.a * M.d = M.b * M.c + 1

/-- Cohn left generator `A = [[2, 1], [1, 1]]`. -/
def Mat2.cohnA : Mat2 := ⟨2, 1, 1, 1⟩

/-- Cohn right generator `B = [[5, 2], [2, 1]]`. -/
def Mat2.cohnB : Mat2 := ⟨5, 2, 2, 1⟩

/-- Cohn tree node pair `(L, R)` reached from `(L₀, R₀)` along path `ps`. The middle
matrix at the node is `M = Mat2.mul L R`. -/
def cohnFrom : Mat2 → Mat2 → List Bool → Mat2 × Mat2
  | L, R, [] => (L, R)
  | L, R, false :: ps => cohnFrom L (Mat2.mul L R) ps
  | L, R, true :: ps => cohnFrom (Mat2.mul L R) R ps

/-- Structural invariants preserved at every node `(L, R)` of the Cohn tree. -/
def CohnInv (L R : Mat2) : Prop :=
  L.IsSL2 ∧ R.IsSL2 ∧
  L.tr = 3 * L.b ∧ R.tr = 3 * R.b ∧ (Mat2.mul L R).tr = 3 * (Mat2.mul L R).b ∧
  0 < L.b ∧ 0 < R.b ∧
  L.b < 2 * L.d ∧ 2 * L.d ≤ 2 * L.b ∧
  R.b ≤ 2 * R.d ∧ 2 * R.d < 2 * R.b ∧
  L.b ^ 2 + R.b ^ 2 + (Mat2.mul L R).b ^ 2 = 3 * L.b * R.b * (Mat2.mul L R).b

/-! ## 3. Parameterized Finite Tree Certificate Definitions -/

/-- Parameterized exhaustive finite tree-search hypothesis: every Markov number
`z ≤ Zmax` has at most one normalized Markov triple. -/
def MarkovUniqueUpTo (Zmax : ℕ) : Prop :=
  ∀ z : ℕ, z ≤ Zmax → IsUniqueMarkov z

/-- External compute-scale tree certificate hypothesis: every Markov number
`z ≤ 10^300` has at most one normalized Markov triple (externally certified
across 86,518 triples in `m1_verify.py`). -/
def MarkovUniqueUpTo10Pow300 : Prop :=
  MarkovUniqueUpTo (10 ^ 300)

/-! ## 4. Companion-Width Definitions -/

/-- Vieta companion coordinate `m = 3 x y - z`. -/
def companionM (x y z : ℕ) : ℕ := 3 * x * y - z

/-- Difference companion width `D = 3 (y - x)`. -/
def companionD (x y : ℕ) : ℕ := 3 * (y - x)

/-- Sum companion width `S = 3 (x + y)`. -/
def companionS (x y : ℕ) : ℕ := 3 * (x + y)

/-- Non-Fibonacci (`5 z^2 - 4 ≠ □`) and non-Pell (`2 z^2 - 1 ≠ □`) condition,
stated subtraction-free over `ℕ`. -/
def IsNonFibNonPell (z : ℕ) : Prop :=
  (∀ k : ℕ, k ^ 2 + 4 ≠ 5 * z ^ 2) ∧ (∀ k : ℕ, k ^ 2 + 1 ≠ 2 * z ^ 2)

/-! ## 5. Generalized Markov Equation Definitions -/

/-- Generalized Markov Diophantine equation `x^2 + y^2 + z^2 = a * x * y * z + b`. -/
def IsGenMarkov (a b x y z : ℤ) : Prop :=
  x ^ 2 + y ^ 2 + z ^ 2 = a * x * y * z + b

/-- Positive ordered solution `1 ≤ x ≤ y ≤ z` to the generalized Markov equation. -/
def IsPosOrderedGenMarkov (a b x y z : ℤ) : Prop :=
  1 ≤ x ∧ x ≤ y ∧ y ≤ z ∧ IsGenMarkov a b x y z

/-- Strictly ordered positive solution `1 ≤ x < y < z` to the generalized Markov equation. -/
def IsStrictGenMarkov (a b x y z : ℤ) : Prop :=
  1 ≤ x ∧ x < y ∧ y < z ∧ IsGenMarkov a b x y z

/-- Sort three integers into nondecreasing order `(min, mid, max)`. -/
def sortTriple (u v w : ℤ) : ℤ × ℤ × ℤ :=
  let lo := min u (min v w)
  let hi := max u (max v w)
  (lo, u + v + w - lo - hi, hi)

/-- Single positive coordinate Vieta flip (across all 3 coordinates) followed by sorting. -/
def VietaFlipStep (a : ℤ) (t₁ t₂ : ℤ × ℤ × ℤ) : Prop :=
  let (x, y, z) := t₁
  (1 ≤ a * y * z - x ∧ t₂ = sortTriple (a * y * z - x) y z) ∨
  (1 ≤ a * x * z - y ∧ t₂ = sortTriple x (a * x * z - y) z) ∨
  (1 ≤ a * x * y - z ∧ t₂ = sortTriple x y (a * x * y - z))

/-- Strictly sum-reducing positive coordinate Vieta flip. -/
def VietaDescendStep (a : ℤ) (t₁ t₂ : ℤ × ℤ × ℤ) : Prop :=
  VietaFlipStep a t₁ t₂ ∧ t₂.1 + t₂.2.1 + t₂.2.2 < t₁.1 + t₁.2.1 + t₁.2.2

/-- Finite chain of strictly sum-reducing positive coordinate Vieta flips. -/
def VietaDescends (a : ℤ) : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → Prop :=
  Relation.ReflTransGen (VietaDescendStep a)

/-- A triple is a Vieta root if no positive coordinate Vieta flip strictly reduces its sum. -/
def IsVietaRoot (a : ℤ) (t : ℤ × ℤ × ℤ) : Prop :=
  ∀ t' : ℤ × ℤ × ℤ, ¬ VietaDescendStep a t t'

/-- Chebyshev–Lucas sequence `v_0 = 2, v_1 = 3, v_{n+2} = 3 v_{n+1} - v_n`. -/
def chebV : ℕ → ℤ
  | 0 => 2
  | 1 => 3
  | n + 2 => 3 * chebV (n + 1) - chebV n

/-- Exact integer maximum `z_k = (k^4 + 2 k^3 + 3 k^2 + 2 k + 4) / 6` for `k = 6 n + 1`. -/
def zA3 (n : ℕ) : ℤ :=
  216 * (n : ℤ) ^ 4 + 216 * (n : ℤ) ^ 3 + 90 * (n : ℤ) ^ 2 + 18 * (n : ℤ) + 2

/-- Common constant `b_k` shared by `(1, k^2 + k + 2, z_k)` and `(k, k + 1, z_k)` at `a = 3`. -/
def bA3 (n : ℕ) : ℤ :=
  let k : ℤ := 6 * (n : ℤ) + 1
  1 + (k ^ 2 + k + 2) ^ 2 + (zA3 n) ^ 2 - 3 * 1 * (k ^ 2 + k + 2) * (zA3 n)

/-! ## 6. Compared Theorems: Charter Lemma 1 & Charter Corollary 1 -/

theorem cohnFrom_inv (ps : List Bool) :
    let (L, R) := cohnFrom Mat2.cohnA Mat2.cohnB ps
    CohnInv L R := by
  sorry

theorem markov_exists_cohn {x y z : ℕ} (h : IsMarkovTriple x y z) (hz : 5 ≤ z) :
    ∃ ps : List Bool,
      let (L, R) := cohnFrom Mat2.cohnA Mat2.cohnB ps
      (Mat2.mul L R).b = z ∧ ((L.b = x ∧ R.b = y) ∨ (L.b = y ∧ R.b = x)) := by
  sorry

theorem cohn_middle_injective {ps₁ ps₂ : List Bool}
    (heq : Mat2.mul (cohnFrom Mat2.cohnA Mat2.cohnB ps₁).1 (cohnFrom Mat2.cohnA Mat2.cohnB ps₁).2 =
           Mat2.mul (cohnFrom Mat2.cohnA Mat2.cohnB ps₂).1 (cohnFrom Mat2.cohnA Mat2.cohnB ps₂).2) :
    ps₁ = ps₂ := by
  sorry

theorem cohn_node_charRoot {ps : List Bool} :
    let (L, R) := cohnFrom Mat2.cohnA Mat2.cohnB ps
    let M := Mat2.mul L R
    let u := M.b - M.d
    0 < 2 * u ∧ 2 * u < M.b ∧ u ^ 2 + 1 ≡ 0 [MOD M.b] ∧ R.b ≡ u * L.b [MOD M.b] := by
  sorry

theorem markov_exists_charRoot {x y z : ℕ} (h : IsMarkovTriple x y z) (hz : 5 ≤ z) :
    ∃ u : ℕ, IsCharRoot x y z u := by
  sorry

theorem markov_charRoot_unique {x y z u₁ u₂ : ℕ} (h : IsMarkovTriple x y z)
    (hu₁ : IsCharRoot x y z u₁) (hu₂ : IsCharRoot x y z u₂) : u₁ = u₂ := by
  sorry

theorem markov_triple_unique_of_charRoot {x₁ y₁ x₂ y₂ z u : ℕ}
    (h₁ : IsMarkovTriple x₁ y₁ z) (h₂ : IsMarkovTriple x₂ y₂ z) (hz : 5 ≤ z)
    (hu₁ : IsCharRoot x₁ y₁ z u) (hu₂ : IsCharRoot x₂ y₂ z u) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  sorry

theorem markov_pairwise_coprime {x y z : ℕ} (h : IsMarkovTriple x y z) :
    Nat.Coprime x y ∧ Nat.Coprime x z ∧ Nat.Coprime y z := by
  sorry

theorem markov_odd_prime_dvd_mod_four {x y z : ℕ} (h : IsMarkovTriple x y z)
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (hdvd : p ∣ x ∨ p ∣ y ∨ p ∣ z) :
    p % 4 = 1 := by
  sorry

theorem markov_number_mod_four {z : ℕ} (h : IsMarkovNumber z) :
    z % 4 = 1 ∨ z % 4 = 2 := by
  sorry

theorem markov_number_even_mod_32 {z : ℕ} (h : IsMarkovNumber z) (hz2 : 2 ∣ z) :
    z % 32 = 2 := by
  sorry

theorem markov_unique_prime_pow {p k : ℕ} (hp : Nat.Prime p) :
    IsUniqueMarkov (p ^ k) := by
  sorry

theorem markov_unique_two_mul_prime_pow {p k : ℕ} (hp : Nat.Prime p) :
    IsUniqueMarkov (2 * p ^ k) := by
  sorry

/-! ## 7. Compared Theorems: Theorem 1 & Corollary 1.1 -/

theorem markov_collision_vieta_quadratic {x₁ y₁ x₂ y₂ z : ℕ}
    (h₁ : IsMarkovTriple x₁ y₁ z) (h₂ : IsMarkovTriple x₂ y₂ z)
    (hne : (x₁, y₁) ≠ (x₂, y₂)) :
    5 ≤ z ∧
    ∃ u₁ u₂ : ℕ,
      IsCharRoot x₁ y₁ z u₁ ∧ IsCharRoot x₂ y₂ z u₂ ∧ u₁ ≠ u₂ ∧
      let zt := oddPart2 z
      let R := Nat.gcd zt (Int.natAbs ((u₁ : ℤ) - u₂))
      let S := Nat.gcd zt (u₁ + u₂)
      R * S = zt ∧ Nat.Coprime R S ∧ 1 < R ∧ 1 < S ∧
      (∃ X₁ r₁ : ℕ, 1 ≤ X₁ ∧ 1 ≤ r₁ ∧ R ^ 4 = X₁ ^ 2 + 3 * z * r₁ * X₁ + r₁ ^ 2) ∧
      (∃ X₂ r₂ : ℕ, 1 ≤ X₂ ∧ 1 ≤ r₂ ∧ S ^ 4 = X₂ ^ 2 + 3 * z * r₂ * X₂ + r₂ ^ 2) := by
  sorry

theorem theorem1_unitary_collision_bounds {x₁ y₁ x₂ y₂ z : ℕ}
    (h₁ : IsMarkovTriple x₁ y₁ z) (h₂ : IsMarkovTriple x₂ y₂ z)
    (hne : (x₁, y₁) ≠ (x₂, y₂)) :
    5 ≤ z ∧
    ∃ u₁ u₂ : ℕ,
      IsCharRoot x₁ y₁ z u₁ ∧ IsCharRoot x₂ y₂ z u₂ ∧ u₁ ≠ u₂ ∧
      let zt := oddPart2 z
      let R := Nat.gcd zt (Int.natAbs ((u₁ : ℤ) - u₂))
      let S := Nat.gcd zt (u₁ + u₂)
      R * S = zt ∧ Nat.Coprime R S ∧ 1 < R ∧ 1 < S ∧
      (z % 2 = 1 → 27 * z + 82 ≤ (min R S) ^ 4) ∧
      ((z % 48 = 1 ∨ z % 48 = 5 ∨ z % 48 = 17 ∨ z % 48 = 37) →
        72 * z + 73 ≤ (min R S) ^ 4) ∧
      ((z % 48 = 25 ∨ z % 48 = 41) → 63 * z + 58 ≤ (min R S) ^ 4) ∧
      (z % 2 = 0 → z % 32 = 2 ∧ (z % 96 = 2 ∨ z % 96 = 34) ∧
        2 * (R * S) = z ∧ 18 * z + 13 ≤ (min R S) ^ 4) := by
  sorry

theorem cofactor_unicity_of_bound_odd {Zmax Cmax : ℕ}
    (huniq : MarkovUniqueUpTo Zmax) (hcap : Cmax ^ 4 < 27 * Zmax + 82)
    {c p k : ℕ} (hp : Nat.Prime p) (hc1 : 1 ≤ c) (hc : c ≤ Cmax)
    (hodd : (c * p ^ k) % 2 = 1) :
    IsUniqueMarkov (c * p ^ k) := by
  sorry

theorem cofactor_unicity_of_bound_even {Zmax Cmax : ℕ}
    (huniq : MarkovUniqueUpTo Zmax) (hcap : Cmax ^ 4 < 18 * Zmax + 13)
    {c p k : ℕ} (hp : Nat.Prime p) (hc1 : 1 ≤ c) (hc : c ≤ Cmax) :
    IsUniqueMarkov (2 * c * p ^ k) := by
  sorry

theorem corollary1_1_odd (huniq : MarkovUniqueUpTo10Pow300)
    {c p k : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hc1 : 1 ≤ c) (hc : c ≤ 2 * 10 ^ 75) (hodd : (c * p ^ k) % 2 = 1) :
    IsUniqueMarkov (c * p ^ k) := by
  sorry

theorem corollary1_1_even (huniq : MarkovUniqueUpTo10Pow300)
    {c p k : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hc1 : 1 ≤ c) (hc : c ≤ 2 * 10 ^ 75) :
    IsUniqueMarkov (2 * c * p ^ k) := by
  sorry

/-! ## 8. Compared Theorems: Theorem 2 (Companion-Width Obstruction) -/

theorem theorem2_1_companion_bounds {x y z : ℕ} (h : IsMarkovTriple x y z) (hz : 13 ≤ z) :
    (3 * z - 2) * (3 * companionM x y z - 2) = (companionD x y) ^ 2 + 4 ∧
    0 < 2 * companionD x y ∧ 2 * companionD x y < 3 * z - 2 ∧
    (3 * z + 2) * (3 * companionM x y z + 2) = (companionS x y) ^ 2 + 4 ∧
    0 < 2 * companionS x y ∧ 2 * companionS x y < 3 * z + 2 := by
  sorry

theorem theorem2_2_companion_splits {x₁ y₁ x₂ y₂ z : ℕ}
    (h₁ : IsMarkovTriple x₁ y₁ z) (h₂ : IsMarkovTriple x₂ y₂ z)
    (hne : (x₁, y₁) ≠ (x₂, y₂)) :
    13 ≤ z ∧
    companionD x₁ y₁ ≠ companionD x₂ y₂ ∧
    companionS x₁ y₁ ≠ companionS x₂ y₂ ∧
    (z % 2 = 1 →
      (∃ R S : ℕ, R * S = 3 * z - 2 ∧ Nat.Coprime R S ∧ 1 < R ∧ 1 < S ∧
        max R S ≤ companionD x₁ y₁ + companionD x₂ y₂) ∧
      (∃ R S : ℕ, R * S = 3 * z + 2 ∧ Nat.Coprime R S ∧ 1 < R ∧ 1 < S ∧
        max R S ≤ companionS x₁ y₁ + companionS x₂ y₂)) ∧
    (z % 2 = 0 →
      34 ≤ z ∧ 4 ∣ 3 * z - 2 ∧ ((3 * z - 2) / 4) % 2 = 1 ∧
      2 ∣ companionD x₁ y₁ ∧ 2 ∣ companionD x₂ y₂ ∧
      140 * (companionD x₁ y₁ / 2 + companionD x₂ y₂ / 2) < 99 * z ∧
      99 * z < 140 * ((3 * z - 2) / 4) ∧
      ∃ R S : ℕ, R * S = (3 * z - 2) / 4 ∧ Nat.Coprime R S ∧ 1 < R ∧ 1 < S ∧
        max R S ≤ (companionD x₁ y₁ + companionD x₂ y₂) / 2) ∧
    (459 ≤ z → IsNonFibNonPell z →
      5 * (companionS x₁ y₁ + companionS x₂ y₂) < 3 * z + 2) := by
  sorry

theorem nonFibNonPell_x_ge_five {x y z : ℕ} (h : IsMarkovTriple x y z)
    (hz : 13 ≤ z) (hnfp : IsNonFibNonPell z) :
    5 ≤ x ∧ 14 * y < z ∧ (6 ≤ x → 17 * y < z) := by
  sorry

theorem theorem2_3_minus_width_bound {x₁ y₁ x₂ y₂ z : ℕ}
    (h₁ : IsMarkovTriple x₁ y₁ z) (h₂ : IsMarkovTriple x₂ y₂ z)
    (hz : 13 ≤ z) (hnfp : IsNonFibNonPell z) :
    7 * (companionD x₁ y₁ + companionD x₂ y₂) < 3 * z ∧
    5 * (companionD x₁ y₁ + companionD x₂ y₂) < 3 * z - 2 := by
  sorry

theorem theorem2_3_unicity_three_z_sub_two_eq_five_prime_pow {z q e : ℕ}
    (hz : 13 ≤ z) (hodd : z % 2 = 1) (hnfp : IsNonFibNonPell z)
    (hq : Nat.Prime q) (hq2 : q ≠ 2) (he : 1 ≤ e) (hfac : 3 * z - 2 = 5 * q ^ e) :
    IsUniqueMarkov z := by
  sorry

theorem theorem2_3_unicity_three_z_add_two_eq_five_prime_pow {z q e : ℕ}
    (hz : 459 ≤ z) (hodd : z % 2 = 1) (hnfp : IsNonFibNonPell z)
    (hq : Nat.Prime q) (hq2 : q ≠ 2) (he : 1 ≤ e) (hfac : 3 * z + 2 = 5 * q ^ e) :
    IsUniqueMarkov z := by
  sorry

theorem witness_14701_theorem2_3 :
    IsMarkovTriple 29 169 14701 ∧ IsNonFibNonPell 14701 ∧ IsUniqueMarkov 14701 := by
  sorry

theorem witness_1325_triple_escapee :
    IsMarkovTriple 13 34 1325 ∧
    (1325 = 5 ^ 2 * 53 ∧ Nat.Prime 5 ∧ Nat.Prime 53) ∧
    (3 * 1325 - 2 = 29 * 137 ∧ Nat.Prime 29 ∧ Nat.Prime 137) ∧
    (3 * 1325 + 2 = 41 * 97 ∧ Nat.Prime 41 ∧ Nat.Prime 97) := by
  sorry

/-! ## 9. Compared Theorems: Theorem 3 (Generalized Markov Equations) -/

theorem genMarkov_rescale_iff {a : ℤ} (ha : a ≠ 0) (b x y z : ℤ) :
    IsGenMarkov a b x y z ↔ IsGenMarkov 1 (a ^ 2 * b) (a * x) (a * y) (a * z) := by
  sorry

theorem vietaDescends_preserves {a b : ℤ} {t₁ t₂ : ℤ × ℤ × ℤ}
    (h₁ : IsPosOrderedGenMarkov a b t₁.1 t₁.2.1 t₁.2.2) (hdesc : VietaDescends a t₁ t₂) :
    IsPosOrderedGenMarkov a b t₂.1 t₂.2.1 t₂.2.2 := by
  sorry

theorem theorem3_1_chebyshev_multiplicity {n : ℕ} (hn : 5 ≤ n) :
    let sols := (Finset.Icc 1 ((n - 1) / 2)).image (fun j => (chebV j, chebV (n - j), chebV n))
    sols.card = (n - 1) / 2 ∧
    (∀ t ∈ sols, t.2.2 = chebV n ∧ IsStrictGenMarkov 1 4 t.1 t.2.1 t.2.2) := by
  sorry

theorem theorem3_1_single_tree_123 :
    chebV 5 = 123 ∧
    IsStrictGenMarkov 1 4 3 47 123 ∧
    IsStrictGenMarkov 1 4 7 18 123 ∧
    ((3 : ℤ), (47 : ℤ), (123 : ℤ)) ≠ (7, 18, 123) ∧
    VietaDescends 1 (3, 47, 123) (2, 3, 3) ∧
    VietaDescends 1 (7, 18, 123) (2, 3, 3) ∧
    IsVietaRoot 1 (2, 3, 3) := by
  sorry

theorem theorem3_2_parabolic_family {m y : ℤ} (hm : 1 ≤ m) (hy : m + 3 ≤ y) :
    let z := y * (y + m) - 2
    IsStrictGenMarkov 1 (4 + m ^ 2) 2 (z - m) z ∧
    IsStrictGenMarkov 1 (4 + m ^ 2) y (y + m) z ∧
    ((2 : ℤ), z - m, z) ≠ (y, y + m, z) := by
  sorry

theorem theorem3_2_b5_single_root {y : ℤ} (hy : 4 ≤ y) :
    let z := y * (y + 1) - 2
    IsStrictGenMarkov 1 5 2 (z - 1) z ∧
    IsStrictGenMarkov 1 5 y (y + 1) z ∧
    ((2 : ℤ), z - 1, z) ≠ (y, y + 1, z) ∧
    VietaDescends 1 (2, z - 1, z) (1, 2, 2) ∧
    VietaDescends 1 (y, y + 1, z) (1, 2, 2) ∧
    IsVietaRoot 1 (1, 2, 2) := by
  sorry

theorem theorem3_2_b5_unique_vieta_root {x y z : ℤ}
    (h : IsPosOrderedGenMarkov 1 5 x y z) (hroot : IsVietaRoot 1 (x, y, z)) :
    x = 1 ∧ y = 2 ∧ z = 2 := by
  sorry

theorem theorem3_2_b5_all_descend {x y z : ℤ}
    (h : IsPosOrderedGenMarkov 1 5 x y z) :
    VietaDescends 1 (x, y, z) (1, 2, 2) := by
  sorry

theorem theorem3_3_a3_infinite_primitive {n : ℕ} (hn : 1 ≤ n) :
    let k : ℤ := 6 * (n : ℤ) + 1
    IsStrictGenMarkov 3 (bA3 n) 1 (k ^ 2 + k + 2) (zA3 n) ∧
    IsStrictGenMarkov 3 (bA3 n) k (k + 1) (zA3 n) ∧
    ((1 : ℤ), k ^ 2 + k + 2, zA3 n) ≠ (k, k + 1, zA3 n) ∧
    Int.gcd (Int.gcd 1 (k ^ 2 + k + 2)) (zA3 n) = 1 ∧
    Int.gcd (Int.gcd k (k + 1)) (zA3 n) = 1 := by
  sorry

theorem theorem3_3_bA3_pos {n : ℕ} (hn : 1 ≤ n) : 0 < bA3 n := by
  sorry

theorem theorem3_3_hyperbolic_b_neg30 :
    IsStrictGenMarkov 3 (-30) 1 128 335 ∧
    IsStrictGenMarkov 3 (-30) 7 16 335 ∧
    ((1 : ℤ), (128 : ℤ), (335 : ℤ)) ≠ (7, 16, 335) ∧
    VietaDescends 3 (1, 128, 335) (1, 5, 7) ∧
    VietaDescends 3 (7, 16, 335) (1, 5, 7) ∧
    IsVietaRoot 3 (1, 5, 7) := by
  sorry

theorem theorem3_3_hyperbolic_b_neg132 :
    IsStrictGenMarkov 3 (-132) 2 133 775 ∧
    IsStrictGenMarkov 3 (-132) 7 37 775 ∧
    ((2 : ℤ), (133 : ℤ), (775 : ℤ)) ≠ (7, 37, 775) ∧
    VietaDescends 3 (2, 133, 775) (2, 5, 7) ∧
    VietaDescends 3 (7, 37, 775) (2, 5, 7) ∧
    IsVietaRoot 3 (2, 5, 7) := by
  sorry

theorem theorem3_3_hyperbolic_b_neg3118494 :
    IsStrictGenMarkov 3 (-3118494) 331 10619 10544656 ∧
    IsStrictGenMarkov 3 (-3118494) 11 319829 10544656 ∧
    ((331 : ℤ), (10619 : ℤ), (10544656 : ℤ)) ≠ (11, 319829, 10544656) ∧
    VietaDescends 3 (331, 10619, 10544656) (11, 304, 331) ∧
    VietaDescends 3 (11, 319829, 10544656) (11, 304, 331) ∧
    IsVietaRoot 3 (11, 304, 331) := by
  sorry

theorem theorem3_3_middle_flip_bridge_1_14 :
    IsPosOrderedGenMarkov 1 14 1 3 4 ∧
    IsPosOrderedGenMarkov 1 14 1 1 4 ∧
    ((1 : ℤ) * 1 * 3 - 4 < 1) ∧
    VietaDescendStep 1 (1, 3, 4) (1, 1, 4) ∧
    VietaDescends 1 (1, 3, 4) (1, 1, 4) ∧
    IsVietaRoot 1 (1, 1, 4) := by
  sorry

end MarkovUnicity
