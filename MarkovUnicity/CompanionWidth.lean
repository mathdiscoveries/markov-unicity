/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MarkovUnicity.Basic

import Mathlib.Tactic

@[expose] public section

namespace MarkovUnicity

/-!
# Companion-Width Unicity (`MarkovUnicity.CompanionWidth`)

Formalizes Theorem 2 of Pod 19 (`markov-unicity`) — **100% unconditional, zero tree search**:
1. Theorem 2(1): Exact companion identities `(3 z - 2)(3 m_i - 2) = D_i^2 + 4` and
   `(3 z + 2)(3 m_i + 2) = S_i^2 + 4` with `0 < 2 D_i < 3 z - 2` and `0 < 2 S_i < 3 z + 2`
   for all `z ≥ 13`, together with elementary slope bounds (`5 y < 2 z` for `x = 1`,
   `5 y < z` for `x = 2`, `14 y < z` for `x ≥ 5`, `17 y < z` for `x ≥ 6`);
2. Theorem 2(2): Nontrivial coprime unitary splits of the odd parts `M_-` of `3 z - 2`
   (both odd `z ≥ 13` and even `z ≥ 34` via the even-`z` sum bridge `99/140 * z < (3 z - 2)/4`)
   and `M_+ = 3 z + 2` (odd `z ≥ 13`), bounded by `D₁ + D₂` (resp. `(D₁ + D₂)/2`, `S₁ + S₂`);
3. Theorem 2(3): Unconditional zero-search elementary proof that every non-Fibonacci,
   non-Pell odd Markov number `z ≥ 13` satisfies `x_i ≥ 5`, `14 y_i < z` (`17 y_i < z` for
   `x_i ≥ 6`), `D₁ + D₂ < (3/7) z` (`z ≥ 13`), and `S₁ + S₂ < (3 z + 2)/5` (`z ≥ 459`),
   implying unicity whenever `3 z - 2 = 5 q^e` (`z ≥ 13`) or `3 z + 2 = 5 q^e` (`z ≥ 459`)
   for any odd prime `q` and `e ≥ 1`.
-/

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

theorem isNonFibNonPell_iff_not_isSquare {z : ℕ} (hz : 1 ≤ z) :
    IsNonFibNonPell z ↔ ¬ IsSquare (5 * z ^ 2 - 4) ∧ ¬ IsSquare (2 * z ^ 2 - 1) := by
  have h5 : 4 ≤ 5 * z ^ 2 := by nlinarith
  have h2 : 1 ≤ 2 * z ^ 2 := by nlinarith
  unfold IsNonFibNonPell IsSquare
  constructor
  · rintro ⟨hF, hP⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨k, hk⟩
      exact hF k (by rw [sq]; omega)
    · rintro ⟨k, hk⟩
      exact hP k (by rw [sq]; omega)
  · rintro ⟨hF, hP⟩
    refine ⟨fun k hk => hF ⟨k, by rw [← sq]; omega⟩,
            fun k hk => hP ⟨k, by rw [← sq]; omega⟩⟩

/-! ## 1. Uniqueness of `y` Given `(x, z)`, Companion Identities, & Slope Bounds -/

/-- For fixed `(x, z)` with `z ≥ 5`, there is at most one normalized Markov triple `(x, y, z)`. -/
theorem markov_y_unique_of_x_z {x y₁ y₂ z : ℕ}
    (h₁ : IsMarkovTriple x y₁ z) (h₂ : IsMarkovTriple x y₂ z) (hz : 5 ≤ z) :
    y₁ = y₂ := by
  have ⟨hx1, _, hy₁z⟩ := markov_strict_of_ge_five h₁ hz
  have ⟨_, _, hy₂z⟩ := markov_strict_of_ge_five h₂ hz
  have heq₁ : (x : ℤ) ^ 2 + y₁ ^ 2 + z ^ 2 = 3 * x * y₁ * z := by exact_mod_cast h₁.2.2.2
  have heq₂ : (x : ℤ) ^ 2 + y₂ ^ 2 + z ^ 2 = 3 * x * y₂ * z := by exact_mod_cast h₂.2.2.2
  have hfac : ((y₁ : ℤ) - y₂) * ((y₁ : ℤ) + y₂ - 3 * x * z) = 0 := by
    linear_combination heq₁ - heq₂
  rcases mul_eq_zero.mp hfac with h0 | hsum
  · omega
  · have : (y₁ : ℤ) + y₂ < 3 * x * z := by
      have : (y₁ : ℤ) < z := by exact_mod_cast hy₁z
      have : (y₂ : ℤ) < z := by exact_mod_cast hy₂z
      have : (1 : ℤ) ≤ x := by exact_mod_cast hx1
      nlinarith
    linarith

/-- Exact companion identities for every normalized Markov triple with `z ≥ 5`. -/
theorem companion_identities {x y z : ℕ} (h : IsMarkovTriple x y z) (hz : 5 ≤ z) :
    1 ≤ companionM x y z ∧ companionM x y z < y ∧
    (3 * z - 2) * (3 * companionM x y z - 2) = (companionD x y) ^ 2 + 4 ∧
    (3 * z + 2) * (3 * companionM x y z + 2) = (companionS x y) ^ 2 + 4 := by
  have ⟨hzlt, hmpos, hmlty, _⟩ := markov_vieta_descend h hz
  have ⟨_, hxy, _⟩ := markov_strict_of_ge_five h hz
  refine ⟨hmpos, hmlty, ?_, ?_⟩
  · have hm_add : companionM x y z + z = 3 * x * y := by
      unfold companionM
      omega
    have hmZ : (companionM x y z : ℤ) + z = 3 * x * y := by exact_mod_cast hm_add
    have heqZ : (x : ℤ) ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z := by exact_mod_cast h.2.2.2
    have hD : (companionD x y : ℤ) = 3 * ((y : ℤ) - x) := by
      unfold companionD
      omega
    have hZ : (3 * (z : ℤ) - 2) * (3 * (companionM x y z : ℤ) - 2) =
        (companionD x y : ℤ) ^ 2 + 4 := by
      rw [hD]
      linear_combination (9 * (z : ℤ) - 6) * hmZ - 9 * heqZ
    zify [show 2 ≤ 3 * z by omega, show 2 ≤ 3 * companionM x y z by omega]
    exact hZ
  · have hm_add : companionM x y z + z = 3 * x * y := by
      unfold companionM
      omega
    have hmZ : (companionM x y z : ℤ) + z = 3 * x * y := by exact_mod_cast hm_add
    have heqZ : (x : ℤ) ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z := by exact_mod_cast h.2.2.2
    have hS : (companionS x y : ℤ) = 3 * ((x : ℤ) + y) := by
      unfold companionS
      push_cast; ring
    have hZ : (3 * (z : ℤ) + 2) * (3 * (companionM x y z : ℤ) + 2) =
        (companionS x y : ℤ) ^ 2 + 4 := by
      rw [hS]
      linear_combination (9 * (z : ℤ) + 6) * hmZ - 9 * heqZ
    exact_mod_cast hZ

/-- Generic quadratic root test for `g(t) = t^2 - 3 x z t + x^2 + z^2`:
if `a ≤ 2 * b` and `b^2 * g(a * z / b) < 0`, then `b * y < a * z`. -/
private theorem markov_slope_test {x y z a b : ℕ} (h : IsMarkovTriple x y z) (hz : 5 ≤ z)
    (hb : 0 < b) (hab : a ≤ 2 * b)
    (hneg : (a : ℤ) ^ 2 * (z : ℤ) ^ 2 - 3 * x * a * b * z ^ 2 +
      (b : ℤ) ^ 2 * ((x : ℤ) ^ 2 + z ^ 2) < 0) :
    b * y < a * z := by
  have ⟨hx1, _, hyz⟩ := markov_strict_of_ge_five h hz
  have heqZ : (x : ℤ) ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z := by exact_mod_cast h.2.2.2
  have hfac : ((a : ℤ) * z - b * y) * ((a : ℤ) * z - b * (3 * x * z - y)) =
      (a : ℤ) ^ 2 * z ^ 2 - 3 * x * a * b * z ^ 2 + (b : ℤ) ^ 2 * ((x : ℤ) ^ 2 + z ^ 2) := by
    linear_combination -(b : ℤ) ^ 2 * heqZ
  have hsecond_neg : (a : ℤ) * z - b * (3 * x * z - y) < 0 := by
    have ha_le : (a : ℤ) ≤ 2 * b := by exact_mod_cast hab
    have hyzZ : (y : ℤ) < z := by exact_mod_cast hyz
    have hxZ : (1 : ℤ) ≤ x := by exact_mod_cast hx1
    have hbZ : (0 : ℤ) < b := by exact_mod_cast hb
    have hzZ : (0 : ℤ) < z := by omega
    have h1 : (a : ℤ) * z ≤ 2 * b * z := mul_le_mul_of_nonneg_right ha_le (le_of_lt hzZ)
    have h2 : (b : ℤ) * z ≤ (b : ℤ) * x * z := by
      have : (b : ℤ) ≤ b * x := le_mul_of_one_le_right (le_of_lt hbZ) hxZ
      exact mul_le_mul_of_nonneg_right this (le_of_lt hzZ)
    have h3 : (b : ℤ) * y < (b : ℤ) * z := mul_lt_mul_of_pos_left hyzZ hbZ
    linarith
  have hfirst_pos : 0 < (a : ℤ) * z - b * y := by nlinarith
  omega

theorem markov_slope_x_eq_1 {y z : ℕ} (h : IsMarkovTriple 1 y z) (hz : 13 ≤ z) :
    5 * y < 2 * z := by
  apply markov_slope_test h (by omega) (by omega) (by omega)
  push_cast
  have : (13 : ℤ) ≤ z := by exact_mod_cast hz
  nlinarith

theorem markov_slope_x_eq_2 {y z : ℕ} (h : IsMarkovTriple 2 y z) (hz : 13 ≤ z) :
    5 * y < z := by
  simpa using markov_slope_test (a := 1) (b := 5) h (by omega) (by omega) (by omega) (by
    push_cast
    have : (13 : ℤ) ≤ z := by exact_mod_cast hz
    nlinarith)

theorem markov_z_gt_15_mul_x {x y z : ℕ} (h : IsMarkovTriple x y z) (hx : 5 ≤ x) :
    15 * x < z := by
  have hz5 : 5 ≤ z := le_trans hx (le_trans h.2.1 h.2.2.1)
  have ⟨hzlt, _, hmlty, _⟩ := markov_vieta_descend h hz5
  have ⟨_, hxy, _⟩ := markov_strict_of_ge_five h hz5
  have hy6 : 6 ≤ y := by omega
  have hm_add : (3 * x * y - z) + z = 3 * x * y := Nat.sub_add_cancel (le_of_lt hzlt)
  nlinarith

/-- Unconditional slope bound `14 y < z` whenever `x ≥ 5`. -/
theorem markov_slope_x_ge_5 {x y z : ℕ} (h : IsMarkovTriple x y z) (hx : 5 ≤ x) :
    14 * y < z := by
  have hz5 : 5 ≤ z := le_trans hx (le_trans h.2.1 h.2.2.1)
  have hz15 : 15 * x < z := markov_z_gt_15_mul_x h hx
  simpa using markov_slope_test (a := 1) (b := 14) h hz5 (by omega) (by omega) (by
    push_cast
    have hxZ : (5 : ℤ) ≤ x := by exact_mod_cast hx
    have hzZ : 15 * (x : ℤ) < z := by exact_mod_cast hz15
    have hsq : 225 * (x : ℤ) ^ 2 < z ^ 2 := by nlinarith
    have hcoeff : 13 ≤ 42 * (x : ℤ) - 197 := by linarith
    have hz2_pos : (0 : ℤ) ≤ z ^ 2 := sq_nonneg (z : ℤ)
    nlinarith)

/-- Unconditional slope bound `17 y < z` whenever `x ≥ 6`. -/
theorem markov_slope_x_ge_6 {x y z : ℕ} (h : IsMarkovTriple x y z) (hx : 6 ≤ x) :
    17 * y < z := by
  have hz5 : 5 ≤ z := by
    have := h.2.1; have := h.2.2.1; omega
  have hz15 : 15 * x < z := markov_z_gt_15_mul_x h (by omega)
  simpa using markov_slope_test (a := 1) (b := 17) h hz5 (by omega) (by omega) (by
    push_cast
    have hxZ : (6 : ℤ) ≤ x := by exact_mod_cast hx
    have hzZ : 15 * (x : ℤ) < z := by exact_mod_cast hz15
    have hsq : 225 * (x : ℤ) ^ 2 < z ^ 2 := by nlinarith
    have hcoeff : 16 ≤ 51 * (x : ℤ) - 290 := by linarith
    have hz2_pos : (0 : ℤ) ≤ z ^ 2 := sq_nonneg (z : ℤ)
    nlinarith)

/-- Band C bound `45 y < 2 z` whenever `x ≥ 15`. -/
theorem markov_slope_x_ge_15 {x y z : ℕ} (h : IsMarkovTriple x y z) (hx : 15 ≤ x) :
    45 * y < 2 * z := by
  have hz5 : 5 ≤ z := by have := h.2.1; have := h.2.2.1; omega
  have ⟨hzlt, _, hmlty, _⟩ := markov_vieta_descend h hz5
  have ⟨_, _, hyz⟩ := markov_strict_of_ge_five h hz5
  have hm_add : (3 * x * y - z) + z = 3 * x * y := Nat.sub_add_cancel (le_of_lt hzlt)
  nlinarith

/-- Every normalized Markov triple has `x = 1`, `x = 2`, or `5 ≤ x` (since `3 ∤ x` and `4 ∤ x`). -/
theorem markov_x_cases {x y z : ℕ} (h : IsMarkovTriple x y z) :
    x = 1 ∨ x = 2 ∨ 5 ≤ x := by
  have hxpos := (markov_pos h).1
  have h3 := (markov_not_dvd_three h).1
  have h4 := (markov_not_dvd_four h).1
  omega

/-- **Theorem 2(1):** Companion identities and strict half-interval bounds
`0 < 2 D < 3 z - 2` and `0 < 2 S < 3 z + 2` for every normalized Markov triple with `z ≥ 13`. -/
theorem theorem2_1_companion_bounds {x y z : ℕ} (h : IsMarkovTriple x y z) (hz : 13 ≤ z) :
    (3 * z - 2) * (3 * companionM x y z - 2) = (companionD x y) ^ 2 + 4 ∧
    0 < 2 * companionD x y ∧ 2 * companionD x y < 3 * z - 2 ∧
    (3 * z + 2) * (3 * companionM x y z + 2) = (companionS x y) ^ 2 + 4 ∧
    0 < 2 * companionS x y ∧ 2 * companionS x y < 3 * z + 2 := by
  have ⟨_, _, hid1, hid2⟩ := companion_identities h (by omega)
  have ⟨hx1, hxy, _⟩ := markov_strict_of_ge_five h (by omega)
  have hDpos : 0 < 2 * companionD x y := by unfold companionD; omega
  have hSpos : 0 < 2 * companionS x y := by unfold companionS; omega
  refine ⟨hid1, hDpos, ?_, hid2, hSpos, ?_⟩
  · rcases markov_x_cases h with rfl | rfl | hx5
    · have := markov_slope_x_eq_1 h hz; unfold companionD; omega
    · have := markov_slope_x_eq_2 h hz; unfold companionD; omega
    · have := markov_slope_x_ge_5 h hx5; unfold companionD; omega
  · rcases markov_x_cases h with rfl | rfl | hx5
    · have := markov_slope_x_eq_1 h hz; unfold companionS; omega
    · have := markov_slope_x_eq_2 h hz; unfold companionS; omega
    · have := markov_slope_x_ge_5 h hx5; unfold companionS; omega

/-! ## 2. Theorem 2(2): Companion Unitary Splits & Even-`z` Sum Bridge -/

theorem companionD_ne_of_collision {x₁ y₁ x₂ y₂ z : ℕ}
    (h₁ : IsMarkovTriple x₁ y₁ z) (h₂ : IsMarkovTriple x₂ y₂ z)
    (hz : 5 ≤ z) (hne : (x₁, y₁) ≠ (x₂, y₂)) :
    companionD x₁ y₁ ≠ companionD x₂ y₂ := by
  intro hDeq
  have ⟨hm₁, _, hid₁, _⟩ := companion_identities h₁ hz
  have ⟨hm₂, _, hid₂, _⟩ := companion_identities h₂ hz
  have ⟨_, hxy₁, _⟩ := markov_strict_of_ge_five h₁ hz
  have ⟨_, hxy₂, _⟩ := markov_strict_of_ge_five h₂ hz
  have hmeq : companionM x₁ y₁ z = companionM x₂ y₂ z := by
    have hmul : (3 * z - 2) * (3 * companionM x₁ y₁ z - 2) =
        (3 * z - 2) * (3 * companionM x₂ y₂ z - 2) := by
      rw [hid₁, hid₂, hDeq]
    have h3m := Nat.mul_left_cancel (by omega : 0 < 3 * z - 2) hmul
    omega
  have hxy_prod : x₁ * y₁ = x₂ * y₂ := by
    have h1 := (markov_vieta_descend h₁ hz).1
    have h2 := (markov_vieta_descend h₂ hz).1
    unfold companionM at hmeq
    have h3 : 3 * (x₁ * y₁) = 3 * (x₂ * y₂) := by
      have ha1 : 3 * x₁ * y₁ = 3 * (x₁ * y₁) := by ring
      have ha2 : 3 * x₂ * y₂ = 3 * (x₂ * y₂) := by ring
      omega
    exact Nat.mul_left_cancel (by omega : 0 < 3) h3
  have hdiff : (y₁ : ℤ) - x₁ = (y₂ : ℤ) - x₂ := by
    unfold companionD at hDeq
    omega
  have hprodZ : (x₁ : ℤ) * y₁ = (x₂ : ℤ) * y₂ := by exact_mod_cast hxy_prod
  have hsum_sq : ((x₁ : ℤ) + y₁) ^ 2 = ((x₂ : ℤ) + y₂) ^ 2 := by
    linear_combination (((y₁ : ℤ) - x₁) + ((y₂ : ℤ) - x₂)) * hdiff + 4 * hprodZ
  have hsum : x₁ + y₁ = x₂ + y₂ := by
    have hfac : ((x₁ : ℤ) + y₁ - ((x₂ : ℤ) + y₂)) * ((x₁ : ℤ) + y₁ + ((x₂ : ℤ) + y₂)) = 0 := by
      linear_combination hsum_sq
    rcases mul_eq_zero.mp hfac with h0 | h0 <;> omega
  exact hne (Prod.ext (by omega) (by omega))

theorem companionS_ne_of_collision {x₁ y₁ x₂ y₂ z : ℕ}
    (h₁ : IsMarkovTriple x₁ y₁ z) (h₂ : IsMarkovTriple x₂ y₂ z)
    (hz : 5 ≤ z) (hne : (x₁, y₁) ≠ (x₂, y₂)) :
    companionS x₁ y₁ ≠ companionS x₂ y₂ := by
  intro hSeq
  have ⟨_, _, _, hid₁⟩ := companion_identities h₁ hz
  have ⟨_, _, _, hid₂⟩ := companion_identities h₂ hz
  have ⟨_, hxy₁, _⟩ := markov_strict_of_ge_five h₁ hz
  have ⟨_, hxy₂, _⟩ := markov_strict_of_ge_five h₂ hz
  have hmeq : companionM x₁ y₁ z = companionM x₂ y₂ z := by
    have hmul : (3 * z + 2) * (3 * companionM x₁ y₁ z + 2) =
        (3 * z + 2) * (3 * companionM x₂ y₂ z + 2) := by
      rw [hid₁, hid₂, hSeq]
    have h3m := Nat.mul_left_cancel (by omega : 0 < 3 * z + 2) hmul
    omega
  have hxy_prod : x₁ * y₁ = x₂ * y₂ := by
    have h1 := (markov_vieta_descend h₁ hz).1
    have h2 := (markov_vieta_descend h₂ hz).1
    unfold companionM at hmeq
    have h3 : 3 * (x₁ * y₁) = 3 * (x₂ * y₂) := by
      have ha1 : 3 * x₁ * y₁ = 3 * (x₁ * y₁) := by ring
      have ha2 : 3 * x₂ * y₂ = 3 * (x₂ * y₂) := by ring
      omega
    exact Nat.mul_left_cancel (by omega : 0 < 3) h3
  have hsum : (x₁ : ℤ) + y₁ = (x₂ : ℤ) + y₂ := by
    unfold companionS at hSeq
    omega
  have hprodZ : (x₁ : ℤ) * y₁ = (x₂ : ℤ) * y₂ := by exact_mod_cast hxy_prod
  have hdiff_sq : ((y₁ : ℤ) - x₁) ^ 2 = ((y₂ : ℤ) - x₂) ^ 2 := by
    linear_combination (((x₁ : ℤ) + y₁) + ((x₂ : ℤ) + y₂)) * hsum - 4 * hprodZ
  have hdiff : (y₁ : ℤ) - x₁ = (y₂ : ℤ) - x₂ := by
    have hfac : (((y₁ : ℤ) - x₁) - ((y₂ : ℤ) - x₂)) * (((y₁ : ℤ) - x₁) + ((y₂ : ℤ) - x₂)) = 0 := by
      linear_combination hdiff_sq
    rcases mul_eq_zero.mp hfac with h0 | h0 <;> omega
  exact hne (Prod.ext (by omega) (by omega))

/-- Generic odd-modulus unitary split helper: if `M` is odd, `M ∣ a^2 + c` and `M ∣ b^2 + c`
with `c ∈ {1, 4}`, `a ≠ b`, and `0 < a + b < M`, then `R = gcd(M, |a - b|)` and
`S = gcd(M, a + b)` satisfy `R * S = M`, `Coprime R S`, `1 < R`, `1 < S`, `max R S ≤ a + b`. -/
private theorem odd_companion_split {M a b c : ℕ} (hModd : M % 2 = 1)
    (hc : c = 1 ∨ c = 4)
    (ha : M ∣ a ^ 2 + c) (hb : M ∣ b ^ 2 + c)
    (hne : a ≠ b) (hsum_lt : a + b < M) :
    let R := Nat.gcd M (Int.natAbs ((a : ℤ) - b))
    let S := Nat.gcd M (a + b)
    R * S = M ∧ Nat.Coprime R S ∧ 1 < R ∧ 1 < S ∧ max R S ≤ a + b := by
  set D := Int.natAbs ((a : ℤ) - b)
  set R := Nat.gcd M D
  set S := Nat.gcd M (a + b)
  have hcop : Nat.Coprime R S := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    have hp := Nat.minFac_prime hne1
    set p := (Nat.gcd R S).minFac
    have hpRS : p ∣ Nat.gcd R S := Nat.minFac_dvd _
    have hpR : p ∣ R := dvd_trans hpRS (Nat.gcd_dvd_left R S)
    have hpS : p ∣ S := dvd_trans hpRS (Nat.gcd_dvd_right R S)
    have hpM : p ∣ M := dvd_trans hpR (Nat.gcd_dvd_left M D)
    have hpD : p ∣ D := dvd_trans hpR (Nat.gcd_dvd_right M D)
    have hpSum : p ∣ a + b := dvd_trans hpS (Nat.gcd_dvd_right M (a + b))
    have hp_ne2 : p ≠ 2 := by
      intro hp2; rw [hp2] at hpM; omega
    have hp_diffZ : (p : ℤ) ∣ (a : ℤ) - b := by
      have hpD' : p ∣ Int.natAbs ((a : ℤ) - b) := hpD
      exact Int.dvd_natAbs.mp (by exact_mod_cast hpD')
    have hp_sumZ : (p : ℤ) ∣ (a : ℤ) + b := by exact_mod_cast hpSum
    have hp_2aZ : (p : ℤ) ∣ 2 * (a : ℤ) := by
      have : 2 * (a : ℤ) = ((a : ℤ) + b) + ((a : ℤ) - b) := by ring
      rw [this]; exact dvd_add hp_sumZ hp_diffZ
    have hp_2a : p ∣ 2 * a := by exact_mod_cast hp_2aZ
    have hp_a : p ∣ a := (hp.dvd_mul.mp hp_2a).resolve_left (fun h2 => hp_ne2 (by
      have := Nat.le_of_dvd (by omega) h2; have := hp.two_le; omega))
    have hpc : p ∣ c := (Nat.dvd_add_right (dvd_pow hp_a (by omega : 2 ≠ 0))).mp (dvd_trans hpM ha)
    rcases hc with rfl | rfl
    · exact hp.not_dvd_one hpc
    · have hp_dvd2 : p ∣ 2 := hp.dvd_of_dvd_pow (by simpa using hpc : p ∣ 2 ^ 2)
      have := Nat.le_of_dvd (by omega) hp_dvd2
      have := hp.two_le
      omega
  have hMdvd : M ∣ D * (a + b) := by
    have hZ : (M : ℤ) ∣ ((a : ℤ) - b) * ((a : ℤ) + b) := by
      have h1Z : (M : ℤ) ∣ (a : ℤ) ^ 2 + c := by exact_mod_cast ha
      have h2Z : (M : ℤ) ∣ (b : ℤ) ^ 2 + c := by exact_mod_cast hb
      have : ((a : ℤ) - b) * ((a : ℤ) + b) = ((a : ℤ) ^ 2 + c) - ((b : ℤ) ^ 2 + c) := by ring
      rw [this]; exact dvd_sub h1Z h2Z
    have hnat : M ∣ Int.natAbs (((a : ℤ) - b) * ((a : ℤ) + b)) := by
      exact_mod_cast Int.dvd_natAbs.mpr hZ
    rw [Int.natAbs_mul] at hnat
    have hsumAbs : Int.natAbs ((a : ℤ) + b) = a + b := by omega
    rw [hsumAbs] at hnat
    exact hnat
  have hRS : R * S = M :=
    Nat.dvd_antisymm (hcop.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left M D) (Nat.gcd_dvd_left M (a + b)))
      (dvd_gcd_mul_gcd_of_dvd_mul hMdvd)
  have hDpos : 0 < D := by simp only [D]; omega
  have hDle : D ≤ a + b := by simp only [D]; omega
  have hSumpos : 0 < a + b := by omega
  have hRle : R ≤ a + b := le_trans (Nat.gcd_le_right M hDpos) hDle
  have hSle : S ≤ a + b := Nat.gcd_le_right M hSumpos
  have hRlt : R < M := lt_of_le_of_lt hRle hsum_lt
  have hSlt : S < M := lt_of_le_of_lt hSle hsum_lt
  have hR1 : 1 < R := by
    by_contra h
    have : R = 0 ∨ R = 1 := by omega
    rcases this with h0 | h1
    · rw [h0, zero_mul] at hRS; omega
    · rw [h1, one_mul] at hRS; omega
  have hS1 : 1 < S := by
    by_contra h
    have : S = 0 ∨ S = 1 := by omega
    rcases this with h0 | h1
    · rw [h0, mul_zero] at hRS; omega
    · rw [h1, mul_one] at hRS; omega
  exact ⟨hRS, hcop, hR1, hS1, max_le hRle hSle⟩

/-- **Theorem 2(2) (Even-`z` Sum Bridge):** For any even Markov collision at `z ≥ 34`,
`M_- = (3 z - 2) / 4` is odd, `D₁/2 + D₂/2 < (99/140) z < (3 z - 2)/4 = M_-`. -/
theorem theorem2_2_even_sum_bridge {x₁ y₁ x₂ y₂ z : ℕ}
    (h₁ : IsMarkovTriple x₁ y₁ z) (h₂ : IsMarkovTriple x₂ y₂ z)
    (hne : (x₁, y₁) ≠ (x₂, y₂)) (hev : z % 2 = 0) (hz : 34 ≤ z) :
    4 ∣ 3 * z - 2 ∧ ((3 * z - 2) / 4) % 2 = 1 ∧
    2 ∣ companionD x₁ y₁ ∧ 2 ∣ companionD x₂ y₂ ∧
    140 * (companionD x₁ y₁ / 2 + companionD x₂ y₂ / 2) < 99 * z ∧
    99 * z < 140 * ((3 * z - 2) / 4) ∧
    companionD x₁ y₁ / 2 + companionD x₂ y₂ / 2 < (3 * z - 2) / 4 := by
  have h2z : 2 ∣ z := Nat.dvd_of_mod_eq_zero hev
  have hz32 : z % 32 = 2 := markov_even_mod_32 h₁ h2z
  have h4div : 4 ∣ 3 * z - 2 := ⟨(3 * z - 2) / 4, by omega⟩
  have hModd : ((3 * z - 2) / 4) % 2 = 1 := by omega
  have ⟨hx₁4, hy₁4⟩ := markov_even_xy_mod_four h₁ h2z
  have ⟨hx₂4, hy₂4⟩ := markov_even_xy_mod_four h₂ h2z
  have ⟨_, hxy₁, _⟩ := markov_strict_of_ge_five h₁ (by omega)
  have ⟨_, hxy₂, _⟩ := markov_strict_of_ge_five h₂ (by omega)
  have h2D₁ : 2 ∣ companionD x₁ y₁ := by unfold companionD; omega
  have h2D₂ : 2 ∣ companionD x₂ y₂ := by unfold companionD; omega
  have hx_cases : ∀ x y, IsMarkovTriple x y z → x = 1 ∨ 5 ≤ x := by
    intro x y hxy
    rcases markov_x_cases hxy with rfl | rfl | hx5
    · exact Or.inl rfl
    · exfalso
      have hcp := (markov_pairwise_coprime hxy).2.1
      exact absurd (Nat.dvd_gcd (dvd_refl 2) h2z) (by rw [hcp.gcd_eq_one]; decide)
    · exact Or.inr hx5
  have hd_x1 : ∀ y, IsMarkovTriple 1 y z → 10 * (companionD 1 y / 2) < 6 * z := by
    intro y h1y
    have hsl := markov_slope_x_eq_1 h1y (by omega)
    have ⟨_, hlt, _⟩ := markov_strict_of_ge_five h1y (by omega)
    unfold companionD
    omega
  have hd_x5 : ∀ x y, IsMarkovTriple x y z → 5 ≤ x → 28 * (companionD x y / 2) < 3 * z := by
    intro x y h5y hx5
    have hsl := markov_slope_x_ge_5 h5y hx5
    have ⟨_, hlt, _⟩ := markov_strict_of_ge_five h5y (by omega)
    unfold companionD
    omega
  have h140 : 140 * (companionD x₁ y₁ / 2 + companionD x₂ y₂ / 2) < 99 * z := by
    rcases hx_cases x₁ y₁ h₁ with rfl | hx₁5 <;> rcases hx_cases x₂ y₂ h₂ with rfl | hx₂5
    · exfalso
      have hy := markov_y_unique_of_x_z h₁ h₂ (by omega)
      exact hne (Prod.ext rfl hy)
    · have b1 := hd_x1 y₁ h₁
      have b2 := hd_x5 x₂ y₂ h₂ hx₂5
      omega
    · have b1 := hd_x5 x₁ y₁ h₁ hx₁5
      have b2 := hd_x1 y₂ h₂
      omega
    · have b1 := hd_x5 x₁ y₁ h₁ hx₁5
      have b2 := hd_x5 x₂ y₂ h₂ hx₂5
      omega
  have hbridge : 99 * z < 140 * ((3 * z - 2) / 4) := by omega
  refine ⟨h4div, hModd, h2D₁, h2D₂, h140, hbridge, by omega⟩

/-- **Theorem 2(2) (Odd `3 z - 2` Split):** For an odd Markov collision at `z ≥ 13`,
`3 z - 2 = R_- * S_-` with `Coprime R_- S_-`, `R_-, S_- > 1`, and `max R_- S_- ≤ D₁ + D₂`. -/
theorem theorem2_2_odd_minus_split {x₁ y₁ x₂ y₂ z : ℕ}
    (h₁ : IsMarkovTriple x₁ y₁ z) (h₂ : IsMarkovTriple x₂ y₂ z)
    (hne : (x₁, y₁) ≠ (x₂, y₂)) (hodd : z % 2 = 1) (hz : 13 ≤ z) :
    ∃ R S : ℕ, R * S = 3 * z - 2 ∧ Nat.Coprime R S ∧ 1 < R ∧ 1 < S ∧
      max R S ≤ companionD x₁ y₁ + companionD x₂ y₂ := by
  have ⟨hid₁, _, hD₁lt, _, _, _⟩ := theorem2_1_companion_bounds h₁ hz
  have ⟨hid₂, _, hD₂lt, _, _, _⟩ := theorem2_1_companion_bounds h₂ hz
  have hDne := companionD_ne_of_collision h₁ h₂ (by omega) hne
  have hModd : (3 * z - 2) % 2 = 1 := by omega
  have hdvd₁ : 3 * z - 2 ∣ (companionD x₁ y₁) ^ 2 + 4 := ⟨3 * companionM x₁ y₁ z - 2, hid₁.symm⟩
  have hdvd₂ : 3 * z - 2 ∣ (companionD x₂ y₂) ^ 2 + 4 := ⟨3 * companionM x₂ y₂ z - 2, hid₂.symm⟩
  have hsum_lt : companionD x₁ y₁ + companionD x₂ y₂ < 3 * z - 2 := by omega
  have ⟨hRS, hcop, hR1, hS1, hmax⟩ :=
    odd_companion_split hModd (Or.inr rfl) hdvd₁ hdvd₂ hDne hsum_lt
  exact ⟨_, _, hRS, hcop, hR1, hS1, hmax⟩

/-- **Theorem 2(2) (Even `3 z - 2` Split):** For an even Markov collision at `z ≥ 34`,
`M_- = (3 z - 2) / 4` is odd and splits as `R_- * S_-` with `Coprime R_- S_-`, `R_-, S_- > 1`,
and `max R_- S_- ≤ (D₁ + D₂) / 2`. -/
theorem theorem2_2_even_minus_split {x₁ y₁ x₂ y₂ z : ℕ}
    (h₁ : IsMarkovTriple x₁ y₁ z) (h₂ : IsMarkovTriple x₂ y₂ z)
    (hne : (x₁, y₁) ≠ (x₂, y₂)) (hev : z % 2 = 0) (hz : 34 ≤ z) :
    4 ∣ 3 * z - 2 ∧ ((3 * z - 2) / 4) % 2 = 1 ∧
    ∃ R S : ℕ, R * S = (3 * z - 2) / 4 ∧ Nat.Coprime R S ∧ 1 < R ∧ 1 < S ∧
      max R S ≤ (companionD x₁ y₁ + companionD x₂ y₂) / 2 := by
  have ⟨h4div, hModd, h2D₁, h2D₂, _, _, hsum_lt⟩ := theorem2_2_even_sum_bridge h₁ h₂ hne hev hz
  have ⟨hid₁, _, _, _, _, _⟩ := theorem2_1_companion_bounds h₁ (by omega)
  have ⟨hid₂, _, _, _, _, _⟩ := theorem2_1_companion_bounds h₂ (by omega)
  have hDne := companionD_ne_of_collision h₁ h₂ (by omega) hne
  set M := (3 * z - 2) / 4
  set d₁ := companionD x₁ y₁ / 2
  set d₂ := companionD x₂ y₂ / 2
  have hM4 : 3 * z - 2 = 4 * M := by omega
  have hD₁eq : companionD x₁ y₁ = 2 * d₁ := by omega
  have hD₂eq : companionD x₂ y₂ = 2 * d₂ := by omega
  have hdne : d₁ ≠ d₂ := by omega
  have hdvd₁ : M ∣ d₁ ^ 2 + 1 := by
    refine ⟨3 * companionM x₁ y₁ z - 2, ?_⟩
    rw [hM4, hD₁eq] at hid₁
    nlinarith
  have hdvd₂ : M ∣ d₂ ^ 2 + 1 := by
    refine ⟨3 * companionM x₂ y₂ z - 2, ?_⟩
    rw [hM4, hD₂eq] at hid₂
    nlinarith
  have ⟨hRS, hcop, hR1, hS1, hmax⟩ :=
    odd_companion_split hModd (Or.inl rfl) hdvd₁ hdvd₂ hdne hsum_lt
  have hhalf : d₁ + d₂ = (companionD x₁ y₁ + companionD x₂ y₂) / 2 := by omega
  exact ⟨h4div, hModd, _, _, hRS, hcop, hR1, hS1, le_trans hmax (le_of_eq hhalf)⟩

/-- **Theorem 2(2) (Odd `3 z + 2` Split):** For an odd Markov collision at `z ≥ 13`,
`3 z + 2 = R_+ * S_+` with `Coprime R_+ S_+`, `R_+, S_+ > 1`, and `max R_+ S_+ ≤ S₁ + S₂`. -/
theorem theorem2_2_odd_plus_split {x₁ y₁ x₂ y₂ z : ℕ}
    (h₁ : IsMarkovTriple x₁ y₁ z) (h₂ : IsMarkovTriple x₂ y₂ z)
    (hne : (x₁, y₁) ≠ (x₂, y₂)) (hodd : z % 2 = 1) (hz : 13 ≤ z) :
    ∃ R S : ℕ, R * S = 3 * z + 2 ∧ Nat.Coprime R S ∧ 1 < R ∧ 1 < S ∧
      max R S ≤ companionS x₁ y₁ + companionS x₂ y₂ := by
  have ⟨_, _, _, hid₁, _, hS₁lt⟩ := theorem2_1_companion_bounds h₁ hz
  have ⟨_, _, _, hid₂, _, hS₂lt⟩ := theorem2_1_companion_bounds h₂ hz
  have hSne := companionS_ne_of_collision h₁ h₂ (by omega) hne
  have hModd : (3 * z + 2) % 2 = 1 := by omega
  have hdvd₁ : 3 * z + 2 ∣ (companionS x₁ y₁) ^ 2 + 4 := ⟨3 * companionM x₁ y₁ z + 2, hid₁.symm⟩
  have hdvd₂ : 3 * z + 2 ∣ (companionS x₂ y₂) ^ 2 + 4 := ⟨3 * companionM x₂ y₂ z + 2, hid₂.symm⟩
  have hsum_lt : companionS x₁ y₁ + companionS x₂ y₂ < 3 * z + 2 := by omega
  have ⟨hRS, hcop, hR1, hS1, hmax⟩ :=
    odd_companion_split hModd (Or.inr rfl) hdvd₁ hdvd₂ hSne hsum_lt
  exact ⟨_, _, hRS, hcop, hR1, hS1, hmax⟩

/-! ## 3. Theorem 2(3): Zero-Search Elementary Proof for `3 z ∓ 2 = 5 q^e` -/

/-- Any normalized Markov triple at a non-Fibonacci, non-Pell Markov number `z ≥ 13`
satisfies `x ≥ 5`, `14 y < z`, and `17 y < z` whenever `x ≥ 6`. -/
theorem nonFibNonPell_x_ge_five {x y z : ℕ} (h : IsMarkovTriple x y z)
    (hz : 13 ≤ z) (hnfp : IsNonFibNonPell z) :
    5 ≤ x ∧ 14 * y < z ∧ (6 ≤ x → 17 * y < z) := by
  have hx5 : 5 ≤ x := by
    rcases markov_x_cases h with rfl | rfl | hx5
    · exfalso
      have hsl := markov_slope_x_eq_1 h hz
      have heqZ : 1 + (y : ℤ) ^ 2 + z ^ 2 = 3 * y * z := by
        have := h.2.2.2; exact_mod_cast this
      set k := 3 * z - 2 * y
      have hkZ : (k : ℤ) = 3 * z - 2 * y := by omega
      have hsq : k ^ 2 + 4 = 5 * z ^ 2 := by
        have : (k : ℤ) ^ 2 + 4 = 5 * (z : ℤ) ^ 2 := by
          rw [hkZ]; linear_combination 4 * heqZ
        exact_mod_cast this
      exact hnfp.1 k hsq
    · exfalso
      have hsl := markov_slope_x_eq_2 h hz
      have heqZ : 4 + (y : ℤ) ^ 2 + z ^ 2 = 6 * y * z := by
        have := h.2.2.2; exact_mod_cast this
      set d := 3 * z - y
      have hdZ : (d : ℤ) = 3 * z - y := by omega
      have hd_sq : d ^ 2 = 4 * (2 * z ^ 2 - 1) := by
        have h2z : 1 ≤ 2 * z ^ 2 := by nlinarith
        zify [h2z]
        rw [hdZ]
        linear_combination heqZ
      have hd_even : 2 ∣ d := by
        have h2sq : 2 ∣ d ^ 2 := ⟨2 * (2 * z ^ 2 - 1), by linarith⟩
        exact Nat.prime_two.dvd_of_dvd_pow h2sq
      set k := d / 2
      have hk_eq : d = 2 * k := by omega
      have hsq : k ^ 2 + 1 = 2 * z ^ 2 := by
        rw [hk_eq] at hd_sq
        have : 1 ≤ 2 * z ^ 2 := by nlinarith
        nlinarith
      exact hnfp.2 k hsq
    · exact hx5
  exact ⟨hx5, markov_slope_x_ge_5 h hx5, fun hx6 => markov_slope_x_ge_6 h hx6⟩

/-- In Theorem 2(3), `D₁ + D₂ < (3/7) z` and `5 (D₁ + D₂) < 3 z - 2` for `z ≥ 13`. -/
theorem theorem2_3_minus_width_bound {x₁ y₁ x₂ y₂ z : ℕ}
    (h₁ : IsMarkovTriple x₁ y₁ z) (h₂ : IsMarkovTriple x₂ y₂ z)
    (hz : 13 ≤ z) (hnfp : IsNonFibNonPell z) :
    7 * (companionD x₁ y₁ + companionD x₂ y₂) < 3 * z ∧
    5 * (companionD x₁ y₁ + companionD x₂ y₂) < 3 * z - 2 := by
  have ⟨hx₁5, h14_1, _⟩ := nonFibNonPell_x_ge_five h₁ hz hnfp
  have ⟨hx₂5, h14_2, _⟩ := nonFibNonPell_x_ge_five h₂ hz hnfp
  have ⟨_, hxy₁, _⟩ := markov_strict_of_ge_five h₁ (by omega)
  have ⟨_, hxy₂, _⟩ := markov_strict_of_ge_five h₂ (by omega)
  unfold companionD
  constructor <;> omega

/-- In Theorem 2(3), `S₁ + S₂ < (3 z + 2)/5` across all five admissible band pairs
`(A, B), (A, C), (B, B), (B, C), (C, C)` for distinct triples at `z ≥ 459`. -/
theorem theorem2_3_plus_width_bound {x₁ y₁ x₂ y₂ z : ℕ}
    (h₁ : IsMarkovTriple x₁ y₁ z) (h₂ : IsMarkovTriple x₂ y₂ z)
    (hne : (x₁, y₁) ≠ (x₂, y₂)) (hz : 459 ≤ z) (hnfp : IsNonFibNonPell z) :
    5 * (companionS x₁ y₁ + companionS x₂ y₂) < 3 * z + 2 := by
  suffices ordered : ∀ a₁ b₁ a₂ b₂ : ℕ,
      IsMarkovTriple a₁ b₁ z → IsMarkovTriple a₂ b₂ z →
      (a₁, b₁) ≠ (a₂, b₂) → a₁ ≤ a₂ →
      5 * (companionS a₁ b₁ + companionS a₂ b₂) < 3 * z + 2 by
    rcases le_total x₁ x₂ with hle | hle
    · exact ordered x₁ y₁ x₂ y₂ h₁ h₂ hne hle
    · rw [Nat.add_comm]
      exact ordered x₂ y₂ x₁ y₁ h₂ h₁ (Ne.symm hne) hle
  intro a₁ b₁ a₂ b₂ ha₁ ha₂ hne' hle
  have ⟨h5_1, h14_1, h17_1⟩ := nonFibNonPell_x_ge_five ha₁ (by omega) hnfp
  have ⟨h5_2, _, h17_2⟩ := nonFibNonPell_x_ge_five ha₂ (by omega) hnfp
  have ⟨_, hlt₁, _⟩ := markov_strict_of_ge_five ha₁ (by omega)
  have ⟨_, hlt₂, _⟩ := markov_strict_of_ge_five ha₂ (by omega)
  have ha_ne : a₁ ≠ a₂ := by
    intro heq
    subst heq
    exact hne' (Prod.ext rfl (markov_y_unique_of_x_z ha₁ ha₂ (by omega)))
  have h6_2 : 6 ≤ a₂ := by omega
  have bandA : a₁ = 5 → 14 * companionS a₁ b₁ < 3 * z + 210 := by
    intro h5; unfold companionS; omega
  have bandB : ∀ a b, IsMarkovTriple a b z → 6 ≤ a → a ≤ 14 → 17 * companionS a b < 3 * z + 714 := by
    intro a b hab h6 h14
    have h17 := markov_slope_x_ge_6 hab h6
    unfold companionS; omega
  have bandC : ∀ a b, IsMarkovTriple a b z → 15 ≤ a → 15 * companionS a b < 4 * z := by
    intro a b hab h15
    have h45 := markov_slope_x_ge_15 hab h15
    have ⟨_, hlt, _⟩ := markov_strict_of_ge_five hab (by omega)
    unfold companionS; omega
  by_cases hA1 : a₁ = 5
  · have hb1 := bandA hA1
    by_cases hB2 : a₂ ≤ 14
    · have hb2 := bandB a₂ b₂ ha₂ h6_2 hB2
      omega
    · have hb2 := bandC a₂ b₂ ha₂ (by omega)
      omega
  · by_cases hB1 : a₁ ≤ 14
    · have hb1 := bandB a₁ b₁ ha₁ (by omega) hB1
      by_cases hB2 : a₂ ≤ 14
      · have hb2 := bandB a₂ b₂ ha₂ h6_2 hB2
        omega
      · have hb2 := bandC a₂ b₂ ha₂ (by omega)
        omega
    · have hb1 := bandC a₁ b₁ ha₁ (by omega)
      have hb2 := bandC a₂ b₂ ha₂ (by omega)
      omega

/-- **Theorem 2(2) (Unified Companion Unitary Splits, Even-`z` Sum Bridge, & Plus Width Bound):**
Any two distinct normalized Markov triples `(x₁, y₁, z) ≠ (x₂, y₂, z)` force `13 ≤ z`,
distinct companion widths `D₁ ≠ D₂` and `S₁ ≠ S₂`, nontrivial coprime unitary splits
of `3 z - 2` and `3 z + 2` (for odd `z`) and of `(3 z - 2) / 4` via the even-`z` sum
bridge `140 * (D₁/2 + D₂/2) < 99 * z < 140 * ((3 z - 2) / 4)` (for even `z`), and
`5 * (S₁ + S₂) < 3 * z + 2` whenever `459 ≤ z` and `IsNonFibNonPell z`. -/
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
  have hz5 : 5 ≤ z := (markov_collision_unitary_split h₁ h₂ hne).1
  have hne5 : z ≠ 5 := by
    rintro rfl
    rcases markov_eq_five_iff.mp h₁ with ⟨rfl, rfl⟩
    rcases markov_eq_five_iff.mp h₂ with ⟨rfl, rfl⟩
    exact hne rfl
  have hmod4 := markov_number_mod_four ⟨x₁, y₁, h₁⟩
  have hmod3 : z % 3 ≠ 0 := fun h0 =>
    markov_number_not_dvd_three ⟨x₁, y₁, h₁⟩ (Nat.dvd_of_mod_eq_zero h0)
  have hz34_of_even : z % 2 = 0 → 34 ≤ z := by
    intro hev
    have hz32 := markov_even_mod_32 h₁ (Nat.dvd_of_mod_eq_zero hev)
    omega
  have hz13 : 13 ≤ z := by
    by_cases hev : z % 2 = 0
    · have := hz34_of_even hev; omega
    · omega
  refine ⟨hz13, companionD_ne_of_collision h₁ h₂ hz5 hne,
    companionS_ne_of_collision h₁ h₂ hz5 hne, ?_, ?_, ?_⟩
  · intro hodd
    exact ⟨theorem2_2_odd_minus_split h₁ h₂ hne hodd hz13,
      theorem2_2_odd_plus_split h₁ h₂ hne hodd hz13⟩
  · intro hev
    have hz34 := hz34_of_even hev
    have ⟨h4, hModd, h2D₁, h2D₂, h140, hbridge, _⟩ :=
      theorem2_2_even_sum_bridge h₁ h₂ hne hev hz34
    have ⟨_, _, hsplit⟩ := theorem2_2_even_minus_split h₁ h₂ hne hev hz34
    exact ⟨hz34, h4, hModd, h2D₁, h2D₂, h140, hbridge, hsplit⟩
  · intro hz459 hnfp
    exact theorem2_3_plus_width_bound h₁ h₂ hne hz459 hnfp

/-- Any nontrivial coprime unitary split `R * S = 5 * q^e` (`q` prime, `e ≥ 1`)
forces `q ≠ 5` and `q^e ≤ max R S`. -/
private theorem split_five_mul_prime_pow {q e R S : ℕ} (hq : Nat.Prime q)
    (hRS : R * S = 5 * q ^ e) (hcop : Nat.Coprime R S) (hR : 1 < R) (hS : 1 < S) :
    q ^ e ≤ max R S := by
  by_cases hq5 : q = 5
  · subst hq5
    exfalso
    have hpow : R * S = 5 ^ (e + 1) := by
      rw [hRS, pow_succ']
    exact no_nontrivial_coprime_split_prime_pow (by decide : Nat.Prime 5) hpow hcop hR hS
  · have h5p : Nat.Prime 5 := by decide
    have hcop5q : Nat.Coprime 5 (q ^ e) :=
      ((h5p.coprime_iff_not_dvd).mpr (fun h5q => hq5 ((Nat.prime_dvd_prime_iff_eq h5p hq).mp h5q).symm)).pow_right e
    have hqe_dvd : q ^ e ∣ R * S := ⟨5, by rw [hRS, mul_comm]⟩
    have hsplit : q ^ e ∣ R ∨ q ^ e ∣ S := by
      by_cases hqR : q ∣ R
      · left
        have hndS : ¬ (q ∣ S) := fun hqS => hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hqR hqS)
        exact (((hq.coprime_iff_not_dvd).mpr hndS).pow_left e).dvd_of_dvd_mul_right hqe_dvd
      · right
        exact (((hq.coprime_iff_not_dvd).mpr hqR).pow_left e).dvd_of_dvd_mul_left hqe_dvd
    have hRpos : 0 < R := by omega
    have hSpos : 0 < S := by omega
    rcases hsplit with hRqe | hSqe
    · exact le_trans (Nat.le_of_dvd hRpos hRqe) (le_max_left R S)
    · exact le_trans (Nat.le_of_dvd hSpos hSqe) (le_max_right R S)

/-- **Theorem 2(3) (`3 z - 2 = 5 q^e`, Zero-Search Unicity):** Every odd non-Fibonacci,
non-Pell Markov number `z ≥ 13` with `3 z - 2 = 5 q^e` (`q` odd prime, `e ≥ 1`) is
unconditionally unique with zero tree search. -/
theorem theorem2_3_unicity_three_z_sub_two_eq_five_prime_pow {z q e : ℕ}
    (hz : 13 ≤ z) (hodd : z % 2 = 1) (hnfp : IsNonFibNonPell z)
    (hq : Nat.Prime q) (hq2 : q ≠ 2) (he : 1 ≤ e) (hfac : 3 * z - 2 = 5 * q ^ e) :
    IsUniqueMarkov z := by
  have _ := hq2
  have _ := he
  intro x₁ y₁ x₂ y₂ h₁ h₂
  by_contra hne
  have hpair : (x₁, y₁) ≠ (x₂, y₂) := fun h => hne ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  rcases theorem2_2_odd_minus_split h₁ h₂ hpair hodd hz with ⟨R, S, hRS, hcop, hR, hS, hmax⟩
  rw [hfac] at hRS
  have hqe_le : q ^ e ≤ max R S := split_five_mul_prime_pow hq hRS hcop hR hS
  have h5max : 3 * z - 2 ≤ 5 * (companionD x₁ y₁ + companionD x₂ y₂) := by
    rw [hfac]
    exact Nat.mul_le_mul_left 5 (le_trans hqe_le hmax)
  have hlt := (theorem2_3_minus_width_bound h₁ h₂ hz hnfp).2
  omega

/-- **Theorem 2(3) (`3 z + 2 = 5 q^e`, Zero-Search Unicity):** Every odd non-Fibonacci,
non-Pell Markov number `z ≥ 459` with `3 z + 2 = 5 q^e` (`q` odd prime, `e ≥ 1`) is
unconditionally unique with zero tree search. -/
theorem theorem2_3_unicity_three_z_add_two_eq_five_prime_pow {z q e : ℕ}
    (hz : 459 ≤ z) (hodd : z % 2 = 1) (hnfp : IsNonFibNonPell z)
    (hq : Nat.Prime q) (hq2 : q ≠ 2) (he : 1 ≤ e) (hfac : 3 * z + 2 = 5 * q ^ e) :
    IsUniqueMarkov z := by
  have _ := hq2
  have _ := he
  intro x₁ y₁ x₂ y₂ h₁ h₂
  by_contra hne
  have hpair : (x₁, y₁) ≠ (x₂, y₂) := fun h => hne ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  rcases theorem2_2_odd_plus_split h₁ h₂ hpair hodd (by omega) with ⟨R, S, hRS, hcop, hR, hS, hmax⟩
  rw [hfac] at hRS
  have hqe_le : q ^ e ≤ max R S := split_five_mul_prime_pow hq hRS hcop hR hS
  have h5max : 3 * z + 2 ≤ 5 * (companionS x₁ y₁ + companionS x₂ y₂) := by
    rw [hfac]
    exact Nat.mul_le_mul_left 5 (le_trans hqe_le hmax)
  have hlt := theorem2_3_plus_width_bound h₁ h₂ hpair hz hnfp
  omega

/-- Non-vacuity witness for Theorem 2(3): `(29, 169, 14701)` is a non-Fibonacci,
non-Pell odd Markov triple with `3 * 14701 + 2 = 5 * 8821` (`8821` prime), so
`IsUniqueMarkov 14701` follows unconditionally with zero search. -/
theorem witness_14701_theorem2_3 :
    IsMarkovTriple 29 169 14701 ∧ IsNonFibNonPell 14701 ∧ IsUniqueMarkov 14701 := by
  have hmk : IsMarkovTriple 29 169 14701 := ⟨by omega, by omega, by omega, by norm_num⟩
  have hnfp : IsNonFibNonPell 14701 := by
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · rcases le_or_gt k 32872 with hle | hgt
      · nlinarith
      · have : 32873 ≤ k := by omega
        nlinarith
    · rcases le_or_gt k 20790 with hle | hgt
      · nlinarith
      · have : 20791 ≤ k := by omega
        nlinarith
  have hq : Nat.Prime 8821 := by norm_num
  have huniq : IsUniqueMarkov 14701 :=
    theorem2_3_unicity_three_z_add_two_eq_five_prime_pow (q := 8821) (e := 1)
      (by omega) (by norm_num) hnfp hq (by omega) (by omega) (by norm_num)
  exact ⟨hmk, hnfp, huniq⟩

/-- Charter Prong 3B obstruction witness (F3): `z = 1325` is a normalized Markov number
whose value and both companions `3 z - 2 = 3973` and `3 z + 2 = 3977` simultaneously
have at least two distinct odd prime factors (`1325 = 5^2 * 53`, `3973 = 29 * 137`,
`3977 = 41 * 97`). -/
theorem witness_1325_triple_escapee :
    IsMarkovTriple 13 34 1325 ∧
    (1325 = 5 ^ 2 * 53 ∧ Nat.Prime 5 ∧ Nat.Prime 53) ∧
    (3 * 1325 - 2 = 29 * 137 ∧ Nat.Prime 29 ∧ Nat.Prime 137) ∧
    (3 * 1325 + 2 = 41 * 97 ∧ Nat.Prime 41 ∧ Nat.Prime 97) := by
  refine ⟨⟨by omega, by omega, by omega, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩⟩

end MarkovUnicity
