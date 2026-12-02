/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.LegendreSymbol.Basic

import Mathlib.Tactic

@[expose] public section

namespace MarkovUnicity

/-!
# Markov Unicity Foundation (`MarkovUnicity.Basic`)

Establishes the normalized Markov triple predicate, Vieta descent, pairwise
coprimality, modular invariants (`3 ∤ z`, `4 ∤ z`, `z ≡ 1, 2 (mod 4)`, and
`z ≡ 2 (mod 32)` for even Markov numbers), Charter Lemma 1 (the Cohn
`SL₂(ℤ)` tree, Ping-Pong word injectivity, Stern–Brocot path uniqueness, and
characteristic-root uniqueness), nontrivial coprime unitary splitting of
collisions, and Charter Corollary 1 (unconditional unicity for `p^k` and
`2 * p^k`).
-/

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

/-! ## 1. Elementary Ordering, Degenerate Cases, and Vieta Descent -/

theorem markov_pos {x y z : ℕ} (h : IsMarkovTriple x y z) :
    0 < x ∧ 0 < y ∧ 0 < z := by
  rcases h with ⟨hx, hxy, hyz, _⟩
  exact ⟨hx, lt_of_lt_of_le hx hxy, lt_of_lt_of_le hx (le_trans hxy hyz)⟩

theorem markov_eq_one_iff {x y : ℕ} :
    IsMarkovTriple x y 1 ↔ x = 1 ∧ y = 1 := by
  constructor
  · rintro ⟨hx, hxy, hyz, _⟩
    omega
  · rintro ⟨rfl, rfl⟩
    exact ⟨by omega, by omega, by omega, by norm_num⟩

theorem markov_eq_two_iff {x y : ℕ} :
    IsMarkovTriple x y 2 ↔ x = 1 ∧ y = 1 := by
  constructor
  · rintro ⟨hx, hxy, hyz, heq⟩
    have : x = 1 ∨ x = 2 := by omega
    rcases this with rfl | rfl
    · have : y = 1 ∨ y = 2 := by omega
      rcases this with rfl | rfl
      · exact ⟨rfl, rfl⟩
      · norm_num at heq
    · have : y = 2 := by omega
      subst this
      norm_num at heq
  · rintro ⟨rfl, rfl⟩
    exact ⟨by omega, by omega, by omega, by norm_num⟩

theorem markov_not_three : ¬ IsMarkovNumber 3 := by
  rintro ⟨x, y, hx, hxy, hyz, heq⟩
  have hxle : x ≤ 3 := le_trans hxy hyz
  interval_cases x <;> interval_cases y <;> norm_num at heq

theorem markov_not_four : ¬ IsMarkovNumber 4 := by
  rintro ⟨x, y, hx, hxy, hyz, heq⟩
  have hxle : x ≤ 4 := le_trans hxy hyz
  interval_cases x <;> interval_cases y <;> norm_num at heq

theorem markov_eq_five_iff {x y : ℕ} :
    IsMarkovTriple x y 5 ↔ x = 1 ∧ y = 2 := by
  constructor
  · rintro ⟨hx, hxy, hyz, heq⟩
    have hxle : x ≤ 5 := le_trans hxy hyz
    interval_cases x <;> interval_cases y <;> simp at heq ⊢
  · rintro ⟨rfl, rfl⟩
    exact ⟨by omega, by omega, by omega, by norm_num⟩

theorem markov_ge_five_of_gt_two {x y z : ℕ} (h : IsMarkovTriple x y z) (hz : 2 < z) :
    5 ≤ z := by
  by_contra hlt
  have : z = 3 ∨ z = 4 := by omega
  rcases this with rfl | rfl
  · exact markov_not_three ⟨x, y, h⟩
  · exact markov_not_four ⟨x, y, h⟩

theorem markov_eq_xy_cases {x y z : ℕ} (h : IsMarkovTriple x y z) (hxy : x = y) :
    (x = 1 ∧ y = 1 ∧ z = 1) ∨ (x = 1 ∧ y = 1 ∧ z = 2) := by
  rcases h with ⟨hx, _, hyz, heq⟩
  subst hxy
  have hsq : x ^ 2 ∣ z ^ 2 := by
    refine ⟨3 * z - 2, ?_⟩
    have hle : 2 ≤ 3 * z := by omega
    zify [hle] at heq ⊢
    nlinarith
  have hxz : x ∣ z := (Nat.pow_dvd_pow_iff (by omega : 2 ≠ 0)).mp hsq
  rcases hxz with ⟨k, rfl⟩
  have hkpos : 0 < k := by
    by_contra h0
    have : k = 0 := by omega
    subst this
    omega
  have hred : 2 + k ^ 2 = 3 * k * x := by
    have hx2 : 0 < x ^ 2 := by positivity
    nlinarith
  have hkdvd : k ∣ 2 := ⟨3 * x - k, by
    have : k ≤ 3 * x := by nlinarith
    zify [this] at hred ⊢
    nlinarith⟩
  have hk12 : k = 1 ∨ k = 2 := by
    have hkle : k ≤ 2 := Nat.le_of_dvd (by omega) hkdvd
    omega
  rcases hk12 with rfl | rfl
  · left
    have : x = 1 := by nlinarith
    subst this
    exact ⟨rfl, rfl, rfl⟩
  · right
    have : x = 1 := by nlinarith
    subst this
    exact ⟨rfl, rfl, rfl⟩

theorem markov_eq_yz_cases {x y z : ℕ} (h : IsMarkovTriple x y z) (hyz : y = z) :
    x = 1 ∧ y = 1 ∧ z = 1 := by
  rcases h with ⟨hx, hxy, _, heq⟩
  subst hyz
  have hsq : y ^ 2 ∣ x ^ 2 := by
    refine ⟨3 * x - 2, ?_⟩
    have hle : 2 ≤ 3 * x := by omega
    zify [hle] at heq ⊢
    nlinarith
  have hyx : y ∣ x := (Nat.pow_dvd_pow_iff (by omega : 2 ≠ 0)).mp hsq
  have hle : y ≤ x := Nat.le_of_dvd hx hyx
  have hxy' : x = y := le_antisymm hxy hle
  subst hxy'
  have hx1 : x = 1 := by nlinarith
  subst hx1
  exact ⟨rfl, rfl, rfl⟩

theorem markov_strict_of_ge_five {x y z : ℕ} (h : IsMarkovTriple x y z) (hz : 5 ≤ z) :
    1 ≤ x ∧ x < y ∧ y < z := by
  rcases h with ⟨hx, hxy, hyz, heq⟩
  refine ⟨hx, lt_of_le_of_ne hxy ?_, lt_of_le_of_ne hyz ?_⟩
  · intro heqxy
    rcases markov_eq_xy_cases ⟨hx, hxy, hyz, heq⟩ heqxy with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> omega
  · intro heqyz
    rcases markov_eq_yz_cases ⟨hx, hxy, hyz, heq⟩ heqyz with ⟨_, _, rfl⟩
    omega

theorem markov_vieta_descend {x y z : ℕ} (h : IsMarkovTriple x y z) (hz : 5 ≤ z) :
    z < 3 * x * y ∧ 0 < 3 * x * y - z ∧ 3 * x * y - z < y ∧
      IsMarkovTriple (min x (3 * x * y - z)) (max x (3 * x * y - z)) y := by
  have ⟨hx1, hxy, hyz⟩ := markov_strict_of_ge_five h hz
  rcases h with ⟨hx, _, _, heq⟩
  have hzlt : z < 3 * x * y := by nlinarith
  set z' := 3 * x * y - z with hz'_def
  have hz'add : z' + z = 3 * x * y := Nat.sub_add_cancel (le_of_lt hzlt)
  have hz'pos : 0 < z' := by omega
  have hz'mul : z * z' = x ^ 2 + y ^ 2 := by
    zify at heq hz'add ⊢
    nlinarith
  have hz'lty : z' < y := by
    have hprod : (y : ℤ) * (y - z') = (y : ℤ) ^ 2 - y * z' := by ring
    have hquad : ((y : ℤ) - z) * ((y : ℤ) - z') = (x : ℤ) ^ 2 + (2 - 3 * (x : ℤ)) * (y : ℤ) ^ 2 := by
      zify at hz'add hz'mul
      nlinarith
    have hneg : (x : ℤ) ^ 2 + (2 - 3 * (x : ℤ)) * (y : ℤ) ^ 2 < 0 := by
      have : (x : ℤ) < y := by exact_mod_cast hxy
      have : (1 : ℤ) ≤ x := by exact_mod_cast hx1
      nlinarith
    have hyzZ : (y : ℤ) - z < 0 := by omega
    have hyz'Z : 0 < (y : ℤ) - z' := by nlinarith
    omega
  have heq' : x ^ 2 + z' ^ 2 + y ^ 2 = 3 * x * z' * y := by
    zify at heq hz'add ⊢
    nlinarith
  refine ⟨hzlt, hz'pos, hz'lty, ?_, min_le_max, max_le (le_of_lt hxy) (le_of_lt hz'lty), ?_⟩
  · exact lt_min hx hz'pos
  · rcases le_total x z' with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
      linarith
    · rw [min_eq_right hle, max_eq_left hle]
      linarith

theorem markov_y_ge_five_of_gt_five {x y z : ℕ} (h : IsMarkovTriple x y z) (hz : 5 < z) :
    5 ≤ y := by
  have ⟨_, _, _, hdesc⟩ := markov_vieta_descend h (by omega)
  have ⟨hx1, hxy, hyz⟩ := markov_strict_of_ge_five h (by omega)
  by_contra hlt
  have hy2 : y ≤ 2 := by
    by_contra hgt2
    have := markov_ge_five_of_gt_two hdesc (by omega)
    omega
  have hx' : x = 1 := by omega
  have hy' : y = 2 := by omega
  subst hx' hy'
  rcases h with ⟨_, _, _, heq⟩
  have : z = 1 ∨ z = 5 := by
    have : (z - 1) * (z - 5) = 0 := by
      zify [show 1 ≤ z by omega, show 5 ≤ z by omega] at heq ⊢
      nlinarith
    rcases mul_eq_zero.mp this with h1 | h5 <;> omega
  omega

/-! ## 2. Pairwise Coprimality and Modular Invariants -/

theorem markov_pairwise_coprime {x y z : ℕ} (h : IsMarkovTriple x y z) :
    Nat.Coprime x y ∧ Nat.Coprime x z ∧ Nat.Coprime y z := by
  suffices hall : ∀ z x y : ℕ, IsMarkovTriple x y z →
      Nat.Coprime x y ∧ Nat.Coprime x z ∧ Nat.Coprime y z from hall z x y h
  intro z
  induction z using Nat.strong_induction_on with
  | h z ih =>
    intro x y hxyz
    by_cases hz2 : z ≤ 2
    · have : z = 1 ∨ z = 2 := by
        have := (markov_pos hxyz).2.2
        omega
      rcases this with rfl | rfl
      · rcases markov_eq_one_iff.mp hxyz with ⟨rfl, rfl⟩
        exact ⟨Nat.coprime_one_left 1, Nat.coprime_one_left 1, Nat.coprime_one_left 1⟩
      · rcases markov_eq_two_iff.mp hxyz with ⟨rfl, rfl⟩
        exact ⟨Nat.coprime_one_left 1, Nat.coprime_one_left 2, Nat.coprime_one_left 2⟩
    · have hz5 : 5 ≤ z := markov_ge_five_of_gt_two hxyz (by omega)
      have ⟨hzlt, _, _, hdesc⟩ := markov_vieta_descend hxyz hz5
      have ⟨_, hxy, hyz⟩ := markov_strict_of_ge_five hxyz hz5
      have ⟨hcp_ab, hcp_ay, hcp_by⟩ := ih y hyz (min x (3 * x * y - z)) (max x (3 * x * y - z)) hdesc
      have hcp_xy : Nat.Coprime x y := by
        rcases le_total x (3 * x * y - z) with hle | hle
        · rwa [min_eq_left hle] at hcp_ay
        · rwa [max_eq_left hle] at hcp_by
      have hcp_z'y : Nat.Coprime (3 * x * y - z) y := by
        rcases le_total x (3 * x * y - z) with hle | hle
        · rwa [max_eq_right hle] at hcp_by
        · rwa [min_eq_right hle] at hcp_ay
      have hcp_xz' : Nat.Coprime x (3 * x * y - z) := by
        rcases le_total x (3 * x * y - z) with hle | hle
        · rwa [min_eq_left hle, max_eq_right hle] at hcp_ab
        · rw [min_eq_right hle, max_eq_left hle] at hcp_ab
          exact hcp_ab.symm
      have hadd : (3 * x * y - z) + z = 3 * x * y := Nat.sub_add_cancel (le_of_lt hzlt)
      refine ⟨hcp_xy, ?_, ?_⟩
      · rw [Nat.coprime_iff_gcd_eq_one]
        set d := Nat.gcd x z
        have hdx : d ∣ x := Nat.gcd_dvd_left x z
        have hdz : d ∣ z := Nat.gcd_dvd_right x z
        have hdz' : d ∣ 3 * x * y - z := by
          have hmul : d ∣ (3 * x * y - z) + z := by
            rw [hadd]
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdx 3) y
          exact (Nat.dvd_add_left hdz).mp hmul
        exact Nat.dvd_one.mp (hcp_xz'.gcd_eq_one ▸ Nat.dvd_gcd hdx hdz')
      · rw [Nat.coprime_iff_gcd_eq_one]
        set d := Nat.gcd y z
        have hdy : d ∣ y := Nat.gcd_dvd_left y z
        have hdz : d ∣ z := Nat.gcd_dvd_right y z
        have hdz' : d ∣ 3 * x * y - z := by
          have hmul : d ∣ (3 * x * y - z) + z := by
            rw [hadd]
            exact dvd_mul_of_dvd_right hdy (3 * x)
          exact (Nat.dvd_add_left hdz).mp hmul
        exact Nat.dvd_one.mp (hcp_z'y.symm.gcd_eq_one ▸ Nat.dvd_gcd hdy hdz')

theorem markov_not_dvd_three {x y z : ℕ} (h : IsMarkovTriple x y z) :
    ¬ (3 ∣ x) ∧ ¬ (3 ∣ y) ∧ ¬ (3 ∣ z) := by
  have ⟨hxy, hxz, hyz⟩ := markov_pairwise_coprime h
  rcases h with ⟨_, _, _, heq⟩
  have hmod : (x ^ 2 + y ^ 2 + z ^ 2) % 3 = 0 := by
    rw [heq, show 3 * x * y * z = 3 * (x * y * z) by ring, Nat.mul_mod_right]
  have hsq : ∀ n : ℕ, n ^ 2 % 3 = if n % 3 = 0 then 0 else 1 := by
    intro n
    have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases this with h | h | h <;> simp [Nat.pow_mod, h]
  have hsum : (x ^ 2 % 3 + y ^ 2 % 3 + z ^ 2 % 3) % 3 = 0 := by omega
  rw [hsq x, hsq y, hsq z] at hsum
  refine ⟨?_, ?_, ?_⟩ <;> intro hdvd
  · have hx0 : x % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hy0 : y % 3 = 0 := by
      by_contra hne
      by_cases hz0 : z % 3 = 0 <;> simp [hx0, hne, hz0] at hsum
    exact absurd (Nat.dvd_gcd hdvd (Nat.dvd_of_mod_eq_zero hy0)) (by rw [hxy.gcd_eq_one]; decide)
  · have hy0 : y % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hx0 : x % 3 = 0 := by
      by_contra hne
      by_cases hz0 : z % 3 = 0 <;> simp [hy0, hne, hz0] at hsum
    exact absurd (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hx0) hdvd) (by rw [hxy.gcd_eq_one]; decide)
  · have hz0 : z % 3 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hx0 : x % 3 = 0 := by
      by_contra hne
      by_cases hy0 : y % 3 = 0 <;> simp [hz0, hne, hy0] at hsum
    exact absurd (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hx0) hdvd) (by rw [hxz.gcd_eq_one]; decide)

theorem markov_number_not_dvd_three {z : ℕ} (h : IsMarkovNumber z) : ¬ (3 ∣ z) := by
  rcases h with ⟨x, y, hxyz⟩
  exact (markov_not_dvd_three hxyz).2.2

theorem markov_not_dvd_four {x y z : ℕ} (h : IsMarkovTriple x y z) :
    ¬ (4 ∣ x) ∧ ¬ (4 ∣ y) ∧ ¬ (4 ∣ z) := by
  have ⟨hxy, hxz, hyz⟩ := markov_pairwise_coprime h
  rcases h with ⟨_, _, _, heq⟩
  have hodd_sq : ∀ n : ℕ, n % 2 = 1 → n ^ 2 % 4 = 1 := by
    intro n hn
    have : n % 4 = 1 ∨ n % 4 = 3 := by omega
    rcases this with h | h <;> simp [Nat.pow_mod, h]
  have aux : ∀ a b c : ℕ, a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c →
      Nat.Coprime a c → Nat.Coprime b c → ¬ (4 ∣ c) := by
    intro a b c heqc hac hbc h4
    have h2c : 2 ∣ c := dvd_trans (by decide : 2 ∣ 4) h4
    have ha_odd : a % 2 = 1 := by
      by_contra ha
      have h2a : 2 ∣ a := Nat.dvd_of_mod_eq_zero (by omega)
      exact absurd (Nat.dvd_gcd h2a h2c) (by rw [hac.gcd_eq_one]; decide)
    have hb_odd : b % 2 = 1 := by
      by_contra hb
      have h2b : 2 ∣ b := Nat.dvd_of_mod_eq_zero (by omega)
      exact absurd (Nat.dvd_gcd h2b h2c) (by rw [hbc.gcd_eq_one]; decide)
    have hc4 : c % 4 = 0 := Nat.mod_eq_zero_of_dvd h4
    have ha2 := hodd_sq a ha_odd
    have hb2 := hodd_sq b hb_odd
    have hc2 : c ^ 2 % 4 = 0 := by simp [Nat.pow_mod, hc4]
    have hrhs : (3 * a * b * c) % 4 = 0 := by
      rcases h4 with ⟨k, rfl⟩
      rw [show 3 * a * b * (4 * k) = 4 * (3 * a * b * k) by ring, Nat.mul_mod_right]
    omega
  refine ⟨aux y z x (by linarith) hxy.symm hxz.symm,
          aux x z y (by linarith) hxy hyz.symm,
          aux x y z heq hxz hyz⟩

theorem markov_number_not_dvd_four {z : ℕ} (h : IsMarkovNumber z) : ¬ (4 ∣ z) := by
  rcases h with ⟨x, y, hxyz⟩
  exact (markov_not_dvd_four hxyz).2.2

theorem markov_odd_prime_dvd_mod_four {x y z : ℕ} (h : IsMarkovTriple x y z)
    {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (hdvd : p ∣ x ∨ p ∣ y ∨ p ∣ z) :
    p % 4 = 1 := by
  have ⟨hxy, hxz, hyz⟩ := markov_pairwise_coprime h
  rcases h with ⟨_, _, _, heq⟩
  have aux : ∀ a b c : ℕ, a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c →
      Nat.Coprime b c → p ∣ c → p % 4 = 1 := by
    intro a b c heqc hbc hpc
    have : Fact (Nat.Prime p) := ⟨hp⟩
    have hb_not_dvd : ¬ (p ∣ b) := by
      intro hpb
      have : p ∣ 1 := hbc.gcd_eq_one ▸ Nat.dvd_gcd hpb hpc
      exact hp.not_dvd_one this
    have hb_ne : (b : ZMod p) ≠ 0 := by
      rwa [Ne, ZMod.natCast_eq_zero_iff]
    have hsum : (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2 = 0 := by
      have hcast : ((a ^ 2 + b ^ 2 + c ^ 2 : ℕ) : ZMod p) = ((3 * a * b * c : ℕ) : ZMod p) := by
        rw [heqc]
      have hc0 : (c : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff c p).mpr hpc
      push_cast at hcast
      rw [hc0] at hcast
      simpa using hcast
    have hsq : IsSquare (-1 : ZMod p) := by
      refine ⟨(a : ZMod p) * (b : ZMod p)⁻¹, ?_⟩
      have hsqeq : (a : ZMod p) ^ 2 = -((b : ZMod p) ^ 2) := eq_neg_of_add_eq_zero_left hsum
      calc
        (-1 : ZMod p) = -((b : ZMod p) ^ 2) * ((b : ZMod p)⁻¹) ^ 2 := by
          field_simp [hb_ne]
        _ = (a : ZMod p) ^ 2 * ((b : ZMod p)⁻¹) ^ 2 := by rw [hsqeq]
        _ = ((a : ZMod p) * (b : ZMod p)⁻¹) * ((a : ZMod p) * (b : ZMod p)⁻¹) := by ring
    have hne3 : p % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq
    have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    omega
  rcases hdvd with hpx | hpy | hpz
  · exact aux z y x (by linarith) hxy.symm hpx
  · exact aux x z y (by linarith) hyz.symm hpy
  · exact aux x y z heq hyz hpz

private theorem odd_all_prime_mod_four_eq_one {n : ℕ} (hn : 0 < n) (hodd : n % 2 = 1)
    (hprimes : ∀ p : ℕ, Nat.Prime p → p ∣ n → p % 4 = 1) : n % 4 = 1 := by
  suffices ∀ m : ℕ, 0 < m → m % 2 = 1 →
      (∀ p : ℕ, Nat.Prime p → p ∣ m → p % 4 = 1) → m % 4 = 1 from
    this n hn hodd hprimes
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm hmodd hmpr
    by_cases h1 : m = 1
    · subst h1; rfl
    · have hp := Nat.minFac_prime h1
      have hdvd := Nat.minFac_dvd m
      set p := m.minFac
      have hp4 : p % 4 = 1 := hmpr p hp hdvd
      rcases hdvd with ⟨q, hq⟩
      have hqpos : 0 < q := by
        by_contra h0
        have : q = 0 := by omega
        subst this
        omega
      have hqodd : q % 2 = 1 := by
        by_contra hev
        have h2q : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
        have h2m : 2 ∣ m := hq ▸ dvd_mul_of_dvd_right h2q p
        omega
      have hqlt : q < m := by
        have := hp.two_le
        nlinarith
      have hq4 : q % 4 = 1 := ih q hqlt hqpos hqodd (fun r hr hrq =>
        hmpr r hr (hq ▸ dvd_mul_of_dvd_right hrq p))
      rw [hq, Nat.mul_mod, hp4, hq4]

theorem markov_coord_mod_four {x y z : ℕ} (h : IsMarkovTriple x y z) :
    (x % 4 = 1 ∨ x % 4 = 2) ∧ (y % 4 = 1 ∨ y % 4 = 2) ∧ (z % 4 = 1 ∨ z % 4 = 2) := by
  have ⟨hx, hy, hz⟩ := markov_pos h
  have ⟨h4x, h4y, h4z⟩ := markov_not_dvd_four h
  have aux : ∀ c : ℕ, 0 < c → ¬ (4 ∣ c) →
      (∀ p : ℕ, Nat.Prime p → p ≠ 2 → p ∣ c → p % 4 = 1) →
      c % 4 = 1 ∨ c % 4 = 2 := by
    intro c hc h4c hpc
    by_cases hev : c % 2 = 0
    · right
      omega
    · left
      exact odd_all_prime_mod_four_eq_one hc (by omega) (fun p hp hpc' =>
        hpc p hp (by rintro rfl; omega) hpc')
  refine ⟨aux x hx h4x (fun p hp hp2 hpx => markov_odd_prime_dvd_mod_four h hp hp2 (Or.inl hpx)),
          aux y hy h4y (fun p hp hp2 hpy => markov_odd_prime_dvd_mod_four h hp hp2 (Or.inr (Or.inl hpy))),
          aux z hz h4z (fun p hp hp2 hpz => markov_odd_prime_dvd_mod_four h hp hp2 (Or.inr (Or.inr hpz)))⟩

theorem markov_number_mod_four {z : ℕ} (h : IsMarkovNumber z) :
    z % 4 = 1 ∨ z % 4 = 2 := by
  rcases h with ⟨x, y, hxyz⟩
  exact (markov_coord_mod_four hxyz).2.2

theorem markov_even_xy_mod_four {x y z : ℕ} (h : IsMarkovTriple x y z) (hz2 : 2 ∣ z) :
    x % 4 = 1 ∧ y % 4 = 1 := by
  have ⟨_, hxz, hyz⟩ := markov_pairwise_coprime h
  have ⟨hx4, hy4, _⟩ := markov_coord_mod_four h
  have hxodd : x % 2 = 1 := by
    by_contra hx
    have h2x : 2 ∣ x := Nat.dvd_of_mod_eq_zero (by omega)
    exact absurd (Nat.dvd_gcd h2x hz2) (by rw [hxz.gcd_eq_one]; decide)
  have hyodd : y % 2 = 1 := by
    by_contra hy
    have h2y : 2 ∣ y := Nat.dvd_of_mod_eq_zero (by omega)
    exact absurd (Nat.dvd_gcd h2y hz2) (by rw [hyz.gcd_eq_one]; decide)
  omega

/-- Elementary 3-line proof of `z ≡ 2 (mod 32)` for every even Markov number `z`
(Zhang 2007; Stage `S1` Theorem 1 Step 1). -/
theorem markov_even_mod_32 {x y z : ℕ} (h : IsMarkovTriple x y z) (hz2 : 2 ∣ z) :
    z % 32 = 2 := by
  have ⟨hx4, hy4⟩ := markov_even_xy_mod_four h hz2
  have h4z := (markov_not_dvd_four h).2.2
  have ⟨_, _, hzpos⟩ := markov_pos h
  -- Write z = 2 * z̃ with z̃ odd, hence z̃ % 4 = 1, so z = 2 + 8 * c
  have hz8 : z % 8 = 2 := by
    rcases hz2 with ⟨zt, rfl⟩
    have hztpos : 0 < zt := by omega
    have hztodd : zt % 2 = 1 := by omega
    have hzt4 : zt % 4 = 1 := odd_all_prime_mod_four_eq_one hztpos hztodd (fun p hp hpzt =>
      markov_odd_prime_dvd_mod_four h hp (by rintro rfl; omega)
        (Or.inr (Or.inr (dvd_mul_of_dvd_right hpzt 2))))
    omega
  set a : ℤ := ((x / 4 : ℕ) : ℤ)
  set b : ℤ := ((y / 4 : ℕ) : ℤ)
  set c : ℤ := ((z / 8 : ℕ) : ℤ)
  have hx_eq : (x : ℤ) = 1 + 4 * a := by omega
  have hy_eq : (y : ℤ) = 1 + 4 * b := by omega
  have hz_eq : (z : ℤ) = 2 + 8 * c := by omega
  rcases h with ⟨_, _, _, heq⟩
  have heqZ : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2 = 3 * (x : ℤ) * (y : ℤ) * (z : ℤ) := by
    exact_mod_cast heq
  rw [hx_eq, hy_eq, hz_eq] at heqZ
  have hcomb : 8 * c + 16 * (a * (a - 1)) + 16 * (b * (b - 1)) =
      32 * (3 * a * b + 3 * (a + b) * c + 12 * a * b * c - 2 * c ^ 2) := by
    linarith
  have ha_even : (2 : ℤ) ∣ a * (a - 1) := by
    rcases Int.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k * (k + k - 1), by rw [hk]; ring⟩
    · exact ⟨(2 * k + 1) * k, by rw [hk]; ring⟩
  have hb_even : (2 : ℤ) ∣ b * (b - 1) := by
    rcases Int.even_or_odd b with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k * (k + k - 1), by rw [hk]; ring⟩
    · exact ⟨(2 * k + 1) * k, by rw [hk]; ring⟩
  rcases ha_even with ⟨ka, hka⟩
  rcases hb_even with ⟨kb, hkb⟩
  have h32 : (32 : ℤ) ∣ 8 * c := by
    refine ⟨3 * a * b + 3 * (a + b) * c + 12 * a * b * c - 2 * c ^ 2 - ka - kb, ?_⟩
    linarith
  rcases h32 with ⟨m, hm⟩
  have hc4 : (4 : ℤ) ∣ c := ⟨m, by omega⟩
  omega

theorem markov_number_even_mod_32 {z : ℕ} (h : IsMarkovNumber z) (hz2 : 2 ∣ z) :
    z % 32 = 2 := by
  rcases h with ⟨x, y, hxyz⟩
  exact markov_even_mod_32 hxyz hz2

theorem oddPart2_odd_and_mul {z : ℕ} (h : IsMarkovNumber z) :
    oddPart2 z % 2 = 1 ∧ (if z % 2 = 0 then 2 else 1) * oddPart2 z = z := by
  have h4 := markov_number_not_dvd_four h
  unfold oddPart2
  split_ifs with hev <;> omega

/-! ## 3. Cohn `SL₂(ℤ)` Tree, Ping-Pong, Stern–Brocot, and Charter Lemma 1 -/

/-- A `2 × 2` matrix with nonnegative integer entries `[[a, b], [c, d]]`. -/
@[ext]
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

/-- Identity `2 × 2` matrix. -/
def Mat2.one : Mat2 := ⟨1, 0, 0, 1⟩

/-- Cohn left generator `A = [[2, 1], [1, 1]]`. -/
def Mat2.cohnA : Mat2 := ⟨2, 1, 1, 1⟩

/-- Cohn right generator `B = [[5, 2], [2, 1]]`. -/
def Mat2.cohnB : Mat2 := ⟨5, 2, 2, 1⟩

theorem Mat2.mul_assoc (L M N : Mat2) :
    Mat2.mul (Mat2.mul L M) N = Mat2.mul L (Mat2.mul M N) := by
  ext <;> simp [Mat2.mul] <;> ring

theorem Mat2.mul_one (M : Mat2) : Mat2.mul M Mat2.one = M := by
  ext <;> simp [Mat2.mul, Mat2.one]

theorem Mat2.one_mul (M : Mat2) : Mat2.mul Mat2.one M = M := by
  ext <;> simp [Mat2.mul, Mat2.one]

theorem Mat2.isSL2_mul {M N : Mat2} (hM : M.IsSL2) (hN : N.IsSL2) :
    (Mat2.mul M N).IsSL2 := by
  unfold Mat2.IsSL2 at hM hN ⊢
  unfold Mat2.mul
  dsimp
  zify at hM hN ⊢
  linear_combination ((N.a : ℤ) * N.d - N.b * N.c) * hM + hN

/-- Evaluate a binary word (`false ↦ A`, `true ↦ B`) in the Cohn monoid. -/
def evalWord : List Bool → Mat2
  | [] => Mat2.one
  | false :: ws => Mat2.mul Mat2.cohnA (evalWord ws)
  | true :: ws => Mat2.mul Mat2.cohnB (evalWord ws)

theorem evalWord_append (w₁ w₂ : List Bool) :
    evalWord (w₁ ++ w₂) = Mat2.mul (evalWord w₁) (evalWord w₂) := by
  induction w₁ with
  | nil => simp [evalWord, Mat2.one_mul]
  | cons b ws ih =>
    cases b <;> simp [evalWord, ih, Mat2.mul_assoc]

theorem evalWord_nonempty_pos {w : List Bool} (hw : w ≠ []) :
    0 < (evalWord w).a ∧ 0 < (evalWord w).b ∧ 0 < (evalWord w).c ∧ 0 < (evalWord w).d := by
  induction w with
  | nil => exact absurd rfl hw
  | cons b ws ih =>
    cases ws with
    | nil =>
      cases b <;> simp [evalWord, Mat2.mul, Mat2.one, Mat2.cohnA, Mat2.cohnB]
    | cons b' ws' =>
      have ⟨ha, hb, hc, hd⟩ := ih (List.cons_ne_nil b' ws')
      cases b <;> simp [evalWord, Mat2.mul, Mat2.cohnA, Mat2.cohnB] <;> omega

/-- Ping-Pong injectivity of `evalWord` on `{A, B}*`: for any nonempty word `X`,
`(A * X).a < 2 * (A * X).c` while `(B * X).a > 2 * (B * X).c` and `(B * X).d ≥ 3`. -/
theorem evalWord_injective : Function.Injective evalWord := by
  intro w₁
  induction w₁ with
  | nil =>
    intro w₂ heq
    cases w₂ with
    | nil => rfl
    | cons b ws =>
      have ⟨_, hb, _, _⟩ := evalWord_nonempty_pos (List.cons_ne_nil b ws)
      have hb0 : (evalWord (b :: ws)).b = 0 := by
        rw [← heq]; rfl
      omega
  | cons b₁ ws₁ ih =>
    intro w₂ heq
    cases w₂ with
    | nil =>
      have ⟨_, hb, _, _⟩ := evalWord_nonempty_pos (List.cons_ne_nil b₁ ws₁)
      have hb0 : (evalWord (b₁ :: ws₁)).b = 0 := by
        rw [heq]; rfl
      omega
    | cons b₂ ws₂ =>
      have hhead : b₁ = b₂ := by
        cases b₁ <;> cases b₂
        · rfl
        · exfalso
          cases ws₁ with
          | nil =>
            cases ws₂ with
            | nil => simp [evalWord, Mat2.mul, Mat2.one, Mat2.cohnA, Mat2.cohnB] at heq
            | cons x xs =>
              have ⟨ha, _, hc, _⟩ := evalWord_nonempty_pos (List.cons_ne_nil x xs)
              have hA : (evalWord [false]).a = 2 * (evalWord [false]).c := by
                simp [evalWord, Mat2.mul, Mat2.one, Mat2.cohnA]
              have hB : 2 * (evalWord (true :: x :: xs)).c < (evalWord (true :: x :: xs)).a := by
                simp only [evalWord, Mat2.mul, Mat2.cohnB]
                omega
              rw [heq] at hA
              omega
          | cons x₁ xs₁ =>
            have ⟨ha₁, _, hc₁, _⟩ := evalWord_nonempty_pos (List.cons_ne_nil x₁ xs₁)
            have hA : (evalWord (false :: x₁ :: xs₁)).a < 2 * (evalWord (false :: x₁ :: xs₁)).c := by
              simp only [evalWord, Mat2.mul, Mat2.cohnA]
              omega
            cases ws₂ with
            | nil =>
              have hB : 2 * (evalWord [true]).c < (evalWord [true]).a := by
                simp [evalWord, Mat2.mul, Mat2.one, Mat2.cohnB]
              rw [heq] at hA
              omega
            | cons x₂ xs₂ =>
              have ⟨ha₂, _, hc₂, _⟩ := evalWord_nonempty_pos (List.cons_ne_nil x₂ xs₂)
              have hB : 2 * (evalWord (true :: x₂ :: xs₂)).c < (evalWord (true :: x₂ :: xs₂)).a := by
                simp only [evalWord, Mat2.mul, Mat2.cohnB]
                omega
              rw [heq] at hA
              omega
        · exfalso
          cases ws₂ with
          | nil =>
            cases ws₁ with
            | nil => simp [evalWord, Mat2.mul, Mat2.one, Mat2.cohnA, Mat2.cohnB] at heq
            | cons x xs =>
              have ⟨ha, _, hc, _⟩ := evalWord_nonempty_pos (List.cons_ne_nil x xs)
              have hA : (evalWord [false]).a = 2 * (evalWord [false]).c := by
                simp [evalWord, Mat2.mul, Mat2.one, Mat2.cohnA]
              have hB : 2 * (evalWord (true :: x :: xs)).c < (evalWord (true :: x :: xs)).a := by
                simp only [evalWord, Mat2.mul, Mat2.cohnB]
                omega
              rw [← heq] at hA
              omega
          | cons x₂ xs₂ =>
            have ⟨ha₂, _, hc₂, _⟩ := evalWord_nonempty_pos (List.cons_ne_nil x₂ xs₂)
            have hA : (evalWord (false :: x₂ :: xs₂)).a < 2 * (evalWord (false :: x₂ :: xs₂)).c := by
              simp only [evalWord, Mat2.mul, Mat2.cohnA]
              omega
            cases ws₁ with
            | nil =>
              have hB : 2 * (evalWord [true]).c < (evalWord [true]).a := by
                simp [evalWord, Mat2.mul, Mat2.one, Mat2.cohnB]
              rw [← heq] at hA
              omega
            | cons x₁ xs₁ =>
              have ⟨ha₁, _, hc₁, _⟩ := evalWord_nonempty_pos (List.cons_ne_nil x₁ xs₁)
              have hB : 2 * (evalWord (true :: x₁ :: xs₁)).c < (evalWord (true :: x₁ :: xs₁)).a := by
                simp only [evalWord, Mat2.mul, Mat2.cohnB]
                omega
              rw [← heq] at hA
              omega
        · rfl
      subst hhead
      congr 1
      apply ih
      cases b₁
      · -- Cancel left multiplication by A = [[2,1],[1,1]]
        simp only [evalWord, Mat2.mul, Mat2.cohnA] at heq
        have ha := congrArg Mat2.a heq
        have hb := congrArg Mat2.b heq
        have hc := congrArg Mat2.c heq
        have hd := congrArg Mat2.d heq
        dsimp at ha hb hc hd
        ext <;> omega
      · -- Cancel left multiplication by B = [[5,2],[2,1]]
        simp only [evalWord, Mat2.mul, Mat2.cohnB] at heq
        have ha := congrArg Mat2.a heq
        have hb := congrArg Mat2.b heq
        have hc := congrArg Mat2.c heq
        have hd := congrArg Mat2.d heq
        dsimp at ha hb hc hd
        ext <;> omega

/-- Stern–Brocot boundary pairs starting from `((a, b), (c, d))` along path `ps`. -/
def sbFrom : (ℕ × ℕ) × (ℕ × ℕ) → List Bool → (ℕ × ℕ) × (ℕ × ℕ)
  | p, [] => p
  | ((a, b), (c, d)), false :: ps => sbFrom ((a, b), (a + c, b + d)) ps
  | ((a, b), (c, d)), true :: ps => sbFrom ((a + c, b + d), (c, d)) ps

/-- Mediant of a Stern–Brocot boundary pair. -/
def sbMid (p : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ × ℕ :=
  (p.1.1 + p.2.1, p.1.2 + p.2.2)

theorem sbMid_sbFrom_bounds (a b c d : ℕ) (hdet : b * c < a * d) (ps : List Bool) :
    let m := sbMid (sbFrom ((a, b), (c, d)) ps)
    b * m.1 < a * m.2 ∧ m.2 * c < m.1 * d := by
  induction ps generalizing a b c d with
  | nil =>
    simp only [sbFrom, sbMid]
    constructor <;> nlinarith
  | cons dir ps ih =>
    cases dir
    · simp only [sbFrom]
      have hdet' : b * (a + c) < a * (b + d) := by nlinarith
      have ⟨h1, h2⟩ := ih a b (a + c) (b + d) hdet'
      refine ⟨h1, ?_⟩
      nlinarith
    · simp only [sbFrom]
      have hdet' : (b + d) * c < (a + c) * d := by nlinarith
      have ⟨h1, h2⟩ := ih (a + c) (b + d) c d hdet'
      refine ⟨?_, h2⟩
      nlinarith

theorem sbMid_sbFrom_injective (a b c d : ℕ) (hdet : b * c < a * d) :
    Function.Injective (fun ps => sbMid (sbFrom ((a, b), (c, d)) ps)) := by
  intro ps₁
  induction ps₁ generalizing a b c d with
  | nil =>
    intro ps₂ heq
    cases ps₂ with
    | nil => rfl
    | cons dir ps₂ =>
      cases dir
      · have hdet' : b * (a + c) < a * (b + d) := by nlinarith
        have ⟨_, h2⟩ := sbMid_sbFrom_bounds a b (a + c) (b + d) hdet' ps₂
        have hfst := congrArg Prod.fst heq
        have hsnd := congrArg Prod.snd heq
        dsimp [sbFrom, sbMid] at hfst hsnd h2
        rw [← hfst, ← hsnd] at h2
        nlinarith
      · have hdet' : (b + d) * c < (a + c) * d := by nlinarith
        have ⟨h1, _⟩ := sbMid_sbFrom_bounds (a + c) (b + d) c d hdet' ps₂
        have hfst := congrArg Prod.fst heq
        have hsnd := congrArg Prod.snd heq
        dsimp [sbFrom, sbMid] at hfst hsnd h1
        rw [← hfst, ← hsnd] at h1
        nlinarith
  | cons dir₁ ps₁ ih =>
    intro ps₂ heq
    cases ps₂ with
    | nil =>
      cases dir₁
      · have hdet' : b * (a + c) < a * (b + d) := by nlinarith
        have ⟨_, h2⟩ := sbMid_sbFrom_bounds a b (a + c) (b + d) hdet' ps₁
        have hfst := congrArg Prod.fst heq
        have hsnd := congrArg Prod.snd heq
        dsimp [sbFrom, sbMid] at hfst hsnd h2
        rw [hfst, hsnd] at h2
        nlinarith
      · have hdet' : (b + d) * c < (a + c) * d := by nlinarith
        have ⟨h1, _⟩ := sbMid_sbFrom_bounds (a + c) (b + d) c d hdet' ps₁
        have hfst := congrArg Prod.fst heq
        have hsnd := congrArg Prod.snd heq
        dsimp [sbFrom, sbMid] at hfst hsnd h1
        rw [hfst, hsnd] at h1
        nlinarith
    | cons dir₂ ps₂ =>
      cases dir₁ <;> cases dir₂
      · congr 1
        exact ih a b (a + c) (b + d) (by nlinarith) heq
      · exfalso
        have ⟨_, h2⟩ := sbMid_sbFrom_bounds a b (a + c) (b + d) (by nlinarith) ps₁
        have ⟨h1, _⟩ := sbMid_sbFrom_bounds (a + c) (b + d) c d (by nlinarith) ps₂
        simp only [sbFrom] at heq
        rw [heq] at h2
        nlinarith
      · exfalso
        have ⟨h1, _⟩ := sbMid_sbFrom_bounds (a + c) (b + d) c d (by nlinarith) ps₁
        have ⟨_, h2⟩ := sbMid_sbFrom_bounds a b (a + c) (b + d) (by nlinarith) ps₂
        simp only [sbFrom] at heq
        rw [heq] at h1
        nlinarith
      · congr 1
        exact ih (a + c) (b + d) c d (by nlinarith) heq

/-- Cohn tree node pair `(L, R)` reached from `(L₀, R₀)` along path `ps`. The middle
matrix at the node is `M = Mat2.mul L R`. -/
def cohnFrom : Mat2 → Mat2 → List Bool → Mat2 × Mat2
  | L, R, [] => (L, R)
  | L, R, false :: ps => cohnFrom L (Mat2.mul L R) ps
  | L, R, true :: ps => cohnFrom (Mat2.mul L R) R ps

/-- Parallel word tree `(wL, wR)` generating the Cohn node matrices. -/
def wordFrom : List Bool → List Bool → List Bool → List Bool × List Bool
  | wL, wR, [] => (wL, wR)
  | wL, wR, false :: ps => wordFrom wL (wL ++ wR) ps
  | wL, wR, true :: ps => wordFrom (wL ++ wR) wR ps

/-- Abelianization `(count false, count true)` of a binary word. -/
def abelianize (w : List Bool) : ℕ × ℕ :=
  (w.count false, w.count true)

theorem abelianize_append (w₁ w₂ : List Bool) :
    abelianize (w₁ ++ w₂) =
      ((abelianize w₁).1 + (abelianize w₂).1, (abelianize w₁).2 + (abelianize w₂).2) := by
  simp [abelianize, List.count_append]

theorem cohnFrom_append (L R : Mat2) (ps qs : List Bool) :
    cohnFrom L R (ps ++ qs) =
      cohnFrom (cohnFrom L R ps).1 (cohnFrom L R ps).2 qs := by
  induction ps generalizing L R with
  | nil => rfl
  | cons dir ps ih =>
    cases dir <;> simp [cohnFrom, ih]

theorem evalWord_wordFrom (wL wR : List Bool) (ps : List Bool) :
    let (uL, uR) := wordFrom wL wR ps
    (evalWord uL, evalWord uR) = cohnFrom (evalWord wL) (evalWord wR) ps := by
  induction ps generalizing wL wR with
  | nil => rfl
  | cons dir ps ih =>
    cases dir
    · simpa [wordFrom, cohnFrom, evalWord_append] using ih wL (wL ++ wR)
    · simpa [wordFrom, cohnFrom, evalWord_append] using ih (wL ++ wR) wR

theorem abelianize_wordFrom (wL wR : List Bool) (ps : List Bool) :
    let (uL, uR) := wordFrom wL wR ps
    (abelianize uL, abelianize uR) = sbFrom (abelianize wL, abelianize wR) ps := by
  induction ps generalizing wL wR with
  | nil => rfl
  | cons dir ps ih =>
    cases dir
    · simpa [wordFrom, sbFrom, abelianize_append] using ih wL (wL ++ wR)
    · simpa [wordFrom, sbFrom, abelianize_append] using ih (wL ++ wR) wR

/-- Structural invariants preserved at every node `(L, R)` of the Cohn tree. -/
def CohnInv (L R : Mat2) : Prop :=
  L.IsSL2 ∧ R.IsSL2 ∧
  L.tr = 3 * L.b ∧ R.tr = 3 * R.b ∧ (Mat2.mul L R).tr = 3 * (Mat2.mul L R).b ∧
  0 < L.b ∧ 0 < R.b ∧
  L.b < 2 * L.d ∧ 2 * L.d ≤ 2 * L.b ∧
  R.b ≤ 2 * R.d ∧ 2 * R.d < 2 * R.b ∧
  L.b ^ 2 + R.b ^ 2 + (Mat2.mul L R).b ^ 2 = 3 * L.b * R.b * (Mat2.mul L R).b

theorem cohnInv_base : CohnInv Mat2.cohnA Mat2.cohnB := by
  unfold CohnInv Mat2.IsSL2 Mat2.tr Mat2.mul Mat2.cohnA Mat2.cohnB
  norm_num

theorem cohn_middle_relations {L R : Mat2} (h : CohnInv L R) :
    let M := Mat2.mul L R
    M.IsSL2 ∧
    L.d * M.b = L.b * M.d + R.b ∧
    M.d * R.b = R.d * M.b + L.b ∧
    M.b < 2 * M.d ∧ 2 * M.d < 2 * M.b ∧
    (Mat2.mul L M).b + R.b = 3 * L.b * M.b ∧
    (Mat2.mul M R).b + L.b = 3 * R.b * M.b := by
  rcases h with ⟨hLdet, hRdet, hLtr, hRtr, hMtr, hLb, hRb, hLd1, hLd2, hRd1, hRd2, _⟩
  set M := Mat2.mul L R
  have hMdet : M.IsSL2 := Mat2.isSL2_mul hLdet hRdet
  have hrelL : L.d * M.b = L.b * M.d + R.b := by
    unfold Mat2.IsSL2 at hLdet
    change L.d * (L.a * R.b + L.b * R.d) = L.b * (L.c * R.b + L.d * R.d) + R.b
    zify at hLdet ⊢
    linear_combination (R.b : ℤ) * hLdet
  have hrelR : M.d * R.b = R.d * M.b + L.b := by
    unfold Mat2.IsSL2 at hRdet
    unfold Mat2.tr at hRtr hMtr
    have hRaMb : R.a * M.b = R.b * M.a + L.b := by
      change R.a * (L.a * R.b + L.b * R.d) = R.b * (L.a * R.a + L.b * R.c) + L.b
      zify at hRdet ⊢
      linear_combination (L.b : ℤ) * hRdet
    generalize hmb : M.b = mb at hMtr hRaMb ⊢
    generalize hma : M.a = ma at hMtr hRaMb
    generalize hmd : M.d = md at hMtr ⊢
    zify at hRtr hMtr hRaMb ⊢
    linear_combination hRaMb - (mb : ℤ) * hRtr + (R.b : ℤ) * hMtr
  have hMd1 : M.b < 2 * M.d := by
    generalize hmb : M.b = mb at hrelR ⊢
    generalize hmd : M.d = md at hrelR ⊢
    have : R.b * mb < 2 * md * R.b := by nlinarith
    nlinarith
  have hMd2 : 2 * M.d < 2 * M.b := by
    generalize hmb : M.b = mb at hrelL ⊢
    generalize hmd : M.d = md at hrelL ⊢
    have : 2 * L.b * md < 2 * L.b * mb := by nlinarith
    nlinarith
  have hLMb : (Mat2.mul L M).b + R.b = 3 * L.b * M.b := by
    unfold Mat2.tr at hLtr
    change (L.a * M.b + L.b * M.d) + R.b = 3 * L.b * M.b
    generalize hmb : M.b = mb at hrelL ⊢
    generalize hmd : M.d = md at hrelL ⊢
    zify at hLtr hrelL ⊢
    linear_combination (mb : ℤ) * hLtr - hrelL
  have hMRb : (Mat2.mul M R).b + L.b = 3 * R.b * M.b := by
    unfold Mat2.tr at hRtr hMtr
    change (M.a * R.b + M.b * R.d) + L.b = 3 * R.b * M.b
    generalize hma : M.a = ma at hMtr ⊢
    generalize hmb : M.b = mb at hMtr hrelR ⊢
    generalize hmd : M.d = md at hMtr hrelR ⊢
    zify at hMtr hrelR ⊢
    linear_combination (R.b : ℤ) * hMtr - hrelR
  exact ⟨hMdet, hrelL, hrelR, hMd1, hMd2, hLMb, hMRb⟩

theorem cohnInv_left {L R : Mat2} (h : CohnInv L R) :
    CohnInv L (Mat2.mul L R) := by
  have ⟨hMdet, _, _, hMd1, hMd2, hLMb, _⟩ := cohn_middle_relations h
  rcases h with ⟨hLdet, hRdet, hLtr, hRtr, hMtr, hLb, hRb, hLd1, hLd2, _, _, hmk⟩
  set M := Mat2.mul L R
  have hMb : 0 < M.b := by
    change 0 < L.a * R.b + L.b * R.d
    have : 0 < L.d := by omega
    have : 0 < R.d := by omega
    nlinarith
  have hLMtr : (Mat2.mul L M).tr + R.tr = L.tr * M.tr := by
    unfold Mat2.IsSL2 at hLdet
    unfold Mat2.tr
    change (L.a * (L.a * R.a + L.b * R.c) + L.b * (L.c * R.a + L.d * R.c) +
      (L.c * (L.a * R.b + L.b * R.d) + L.d * (L.c * R.b + L.d * R.d))) + (R.a + R.d) =
      (L.a + L.d) * ((L.a * R.a + L.b * R.c) + (L.c * R.b + L.d * R.d))
    zify at hLdet ⊢
    linear_combination -((R.a : ℤ) + R.d) * hLdet
  have hLMtr3 : (Mat2.mul L M).tr = 3 * (Mat2.mul L M).b := by
    generalize h1 : (Mat2.mul L M).tr = tLM at hLMtr ⊢
    generalize h2 : (Mat2.mul L M).b = bLM at hLMb ⊢
    generalize h3 : M.tr = tM at hMtr hLMtr
    generalize h4 : M.b = bM at hMtr hLMb
    zify at hLtr hRtr hMtr hLMb hLMtr ⊢
    linear_combination hLMtr + (L.tr : ℤ) * hMtr + 3 * (bM : ℤ) * hLtr - hRtr - 3 * hLMb
  have hmk' : L.b ^ 2 + M.b ^ 2 + (Mat2.mul L M).b ^ 2 = 3 * L.b * M.b * (Mat2.mul L M).b := by
    generalize h1 : (Mat2.mul L M).b = bLM at hLMb ⊢
    generalize h2 : M.b = bM at hmk hLMb ⊢
    zify at hmk hLMb ⊢
    linear_combination hmk + ((bLM : ℤ) - R.b) * hLMb
  exact ⟨hLdet, hMdet, hLtr, hMtr, hLMtr3, hLb, hMb, hLd1, hLd2, le_of_lt hMd1, hMd2, hmk'⟩

theorem cohnInv_right {L R : Mat2} (h : CohnInv L R) :
    CohnInv (Mat2.mul L R) R := by
  have ⟨hMdet, _, _, hMd1, hMd2, _, hMRb⟩ := cohn_middle_relations h
  rcases h with ⟨hLdet, hRdet, hLtr, hRtr, hMtr, hLb, hRb, _, _, hRd1, hRd2, hmk⟩
  set M := Mat2.mul L R
  have hMb : 0 < M.b := by
    change 0 < L.a * R.b + L.b * R.d
    have : 0 < L.d := by omega
    have : 0 < R.d := by omega
    nlinarith
  have hMRtr : (Mat2.mul M R).tr + L.tr = R.tr * M.tr := by
    unfold Mat2.IsSL2 at hRdet
    unfold Mat2.tr
    change ((L.a * R.a + L.b * R.c) * R.a + (L.a * R.b + L.b * R.d) * R.c +
      ((L.c * R.a + L.d * R.c) * R.b + (L.c * R.b + L.d * R.d) * R.d)) + (L.a + L.d) =
      (R.a + R.d) * ((L.a * R.a + L.b * R.c) + (L.c * R.b + L.d * R.d))
    zify at hRdet ⊢
    linear_combination -((L.a : ℤ) + L.d) * hRdet
  have hMRtr3 : (Mat2.mul M R).tr = 3 * (Mat2.mul M R).b := by
    generalize h1 : (Mat2.mul M R).tr = tMR at hMRtr ⊢
    generalize h2 : (Mat2.mul M R).b = bMR at hMRb ⊢
    generalize h3 : M.tr = tM at hMtr hMRtr
    generalize h4 : M.b = bM at hMtr hMRb
    zify at hLtr hRtr hMtr hMRb hMRtr ⊢
    linear_combination hMRtr + (R.tr : ℤ) * hMtr + 3 * (bM : ℤ) * hRtr - hLtr - 3 * hMRb
  have hmk' : M.b ^ 2 + R.b ^ 2 + (Mat2.mul M R).b ^ 2 = 3 * M.b * R.b * (Mat2.mul M R).b := by
    generalize h1 : (Mat2.mul M R).b = bMR at hMRb ⊢
    generalize h2 : M.b = bM at hmk hMRb ⊢
    zify at hmk hMRb ⊢
    linear_combination hmk + ((bMR : ℤ) - L.b) * hMRb
  exact ⟨hMdet, hRdet, hMtr, hRtr, hMRtr3, hMb, hRb, hMd1, le_of_lt hMd2, hRd1, hRd2, hmk'⟩

theorem cohnFrom_inv (ps : List Bool) :
    let (L, R) := cohnFrom Mat2.cohnA Mat2.cohnB ps
    CohnInv L R := by
  suffices ∀ (L R : Mat2) (ps : List Bool), CohnInv L R →
      CohnInv (cohnFrom L R ps).1 (cohnFrom L R ps).2 from
    this Mat2.cohnA Mat2.cohnB ps cohnInv_base
  intro L R ps
  induction ps generalizing L R with
  | nil => intro h; exact h
  | cons dir ps ih =>
    intro h
    cases dir
    · exact ih L (Mat2.mul L R) (cohnInv_left h)
    · exact ih (Mat2.mul L R) R (cohnInv_right h)

/-- Every normalized Markov triple `(x, y, z)` with `z ≥ 5` occurs at some node of the
binary Cohn tree. -/
theorem markov_exists_cohn {x y z : ℕ} (h : IsMarkovTriple x y z) (hz : 5 ≤ z) :
    ∃ ps : List Bool,
      let (L, R) := cohnFrom Mat2.cohnA Mat2.cohnB ps
      (Mat2.mul L R).b = z ∧ ((L.b = x ∧ R.b = y) ∨ (L.b = y ∧ R.b = x)) := by
  suffices hall : ∀ z x y : ℕ, IsMarkovTriple x y z → 5 ≤ z →
      ∃ ps : List Bool,
        let (L, R) := cohnFrom Mat2.cohnA Mat2.cohnB ps
        (Mat2.mul L R).b = z ∧ ((L.b = x ∧ R.b = y) ∨ (L.b = y ∧ R.b = x)) from
    hall z x y h hz
  intro z
  induction z using Nat.strong_induction_on with
  | h z ih =>
    intro x y hxyz hz5
    by_cases hz_eq : z = 5
    · subst hz_eq
      rcases markov_eq_five_iff.mp hxyz with ⟨rfl, rfl⟩
      refine ⟨[], ?_⟩
      simp [cohnFrom, Mat2.mul, Mat2.cohnA, Mat2.cohnB]
    · have hzgt5 : 5 < z := by omega
      have hy5 : 5 ≤ y := markov_y_ge_five_of_gt_five hxyz hzgt5
      have ⟨hzlt, _, _, hdesc⟩ := markov_vieta_descend hxyz hz5
      have ⟨_, hxy, hyz⟩ := markov_strict_of_ge_five hxyz hz5
      rcases ih y hyz (min x (3 * x * y - z)) (max x (3 * x * y - z)) hdesc hy5 with
        ⟨ps, hMb, hLR⟩
      set L := (cohnFrom Mat2.cohnA Mat2.cohnB ps).1
      set R := (cohnFrom Mat2.cohnA Mat2.cohnB ps).2
      have hinv := cohnFrom_inv ps
      have ⟨_, _, _, _, _, hLMb, hMRb⟩ := cohn_middle_relations hinv
      have hset : (L.b = x ∧ R.b = 3 * x * y - z) ∨ (L.b = 3 * x * y - z ∧ R.b = x) := by
        rcases le_total x (3 * x * y - z) with hle | hle
        · rw [min_eq_left hle, max_eq_right hle] at hLR
          exact hLR
        · rw [min_eq_right hle, max_eq_left hle] at hLR
          exact hLR.symm
      rcases hset with ⟨hLx, hRz'⟩ | ⟨hLz', hRx⟩
      · refine ⟨ps ++ [false], ?_⟩
        rw [cohnFrom_append]
        change (Mat2.mul L (Mat2.mul L R)).b = z ∧
          ((L.b = x ∧ (Mat2.mul L R).b = y) ∨ (L.b = y ∧ (Mat2.mul L R).b = x))
        refine ⟨?_, Or.inl ⟨hLx, hMb⟩⟩
        have hLMb' : (Mat2.mul L (Mat2.mul L R)).b + R.b = 3 * L.b * (Mat2.mul L R).b := hLMb
        rw [hLx, hMb, hRz'] at hLMb'
        omega
      · refine ⟨ps ++ [true], ?_⟩
        rw [cohnFrom_append]
        change (Mat2.mul (Mat2.mul L R) R).b = z ∧
          (((Mat2.mul L R).b = x ∧ R.b = y) ∨ ((Mat2.mul L R).b = y ∧ R.b = x))
        refine ⟨?_, Or.inr ⟨hMb, hRx⟩⟩
        have hMRb' : (Mat2.mul (Mat2.mul L R) R).b + L.b = 3 * R.b * (Mat2.mul L R).b := hMRb
        rw [hRx, hMb, hLz'] at hMRb'
        omega

/-- Distinct Cohn tree paths produce distinct middle matrices `M = L * R`. -/
theorem cohn_middle_injective {ps₁ ps₂ : List Bool}
    (heq : Mat2.mul (cohnFrom Mat2.cohnA Mat2.cohnB ps₁).1 (cohnFrom Mat2.cohnA Mat2.cohnB ps₁).2 =
           Mat2.mul (cohnFrom Mat2.cohnA Mat2.cohnB ps₂).1 (cohnFrom Mat2.cohnA Mat2.cohnB ps₂).2) :
    ps₁ = ps₂ := by
  have hev₁ := evalWord_wordFrom [false] [true] ps₁
  have hev₂ := evalWord_wordFrom [false] [true] ps₂
  have hA : evalWord [false] = Mat2.cohnA := by
    simp [evalWord, Mat2.mul_one]
  have hB : evalWord [true] = Mat2.cohnB := by
    simp [evalWord, Mat2.mul_one]
  rw [hA, hB] at hev₁ hev₂
  set u₁ := wordFrom [false] [true] ps₁
  set u₂ := wordFrom [false] [true] ps₂
  have hw₁ : evalWord (u₁.1 ++ u₁.2) =
      Mat2.mul (cohnFrom Mat2.cohnA Mat2.cohnB ps₁).1 (cohnFrom Mat2.cohnA Mat2.cohnB ps₁).2 := by
    rw [evalWord_append]
    have h1 := congrArg Prod.fst hev₁
    have h2 := congrArg Prod.snd hev₁
    dsimp at h1 h2
    rw [h1, h2]
  have hw₂ : evalWord (u₂.1 ++ u₂.2) =
      Mat2.mul (cohnFrom Mat2.cohnA Mat2.cohnB ps₂).1 (cohnFrom Mat2.cohnA Mat2.cohnB ps₂).2 := by
    rw [evalWord_append]
    have h1 := congrArg Prod.fst hev₂
    have h2 := congrArg Prod.snd hev₂
    dsimp at h1 h2
    rw [h1, h2]
  have hword : u₁.1 ++ u₁.2 = u₂.1 ++ u₂.2 := evalWord_injective (hw₁.trans (heq.trans hw₂.symm))
  have hab := congrArg abelianize hword
  rw [abelianize_append, abelianize_append] at hab
  have hsb₁ := abelianize_wordFrom [false] [true] ps₁
  have hsb₂ := abelianize_wordFrom [false] [true] ps₂
  have hbaseA : abelianize [false] = (1, 0) := by decide
  have hbaseB : abelianize [true] = (0, 1) := by decide
  rw [hbaseA, hbaseB] at hsb₁ hsb₂
  have hmid₁ : ((abelianize u₁.1).1 + (abelianize u₁.2).1,
                (abelianize u₁.1).2 + (abelianize u₁.2).2) =
      sbMid (sbFrom ((1, 0), (0, 1)) ps₁) := by
    unfold sbMid
    rw [← hsb₁]
  have hmid₂ : ((abelianize u₂.1).1 + (abelianize u₂.2).1,
                (abelianize u₂.1).2 + (abelianize u₂.2).2) =
      sbMid (sbFrom ((1, 0), (0, 1)) ps₂) := by
    unfold sbMid
    rw [← hsb₂]
  exact sbMid_sbFrom_injective 1 0 0 1 (by omega) (hmid₁.symm.trans (hab.trans hmid₂))

theorem cohn_node_charRoot {ps : List Bool} :
    let (L, R) := cohnFrom Mat2.cohnA Mat2.cohnB ps
    let M := Mat2.mul L R
    let u := M.b - M.d
    0 < 2 * u ∧ 2 * u < M.b ∧ u ^ 2 + 1 ≡ 0 [MOD M.b] ∧ R.b ≡ u * L.b [MOD M.b] := by
  have hinv := cohnFrom_inv ps
  have ⟨hMdet, hrelL, _, hMd1, hMd2, _, _⟩ := cohn_middle_relations hinv
  rcases hinv with ⟨_, _, _, _, hMtr, _, _, _, _, _, _, _⟩
  set L := (cohnFrom Mat2.cohnA Mat2.cohnB ps).1
  set R := (cohnFrom Mat2.cohnA Mat2.cohnB ps).2
  set M := Mat2.mul L R
  set u := M.b - M.d
  have hle : M.d ≤ M.b := by omega
  have hu1 : 0 < 2 * u := by omega
  have hu2 : 2 * u < M.b := by omega
  refine ⟨hu1, hu2, ?_, ?_⟩
  · -- M.a = 3*M.b - M.d = 2*M.b + u, and M.a * M.d = M.b * M.c + 1
    rw [Nat.modEq_zero_iff_dvd]
    unfold Mat2.IsSL2 at hMdet
    unfold Mat2.tr at hMtr
    refine ⟨2 * M.b - u - M.c, ?_⟩
    have huZ : (u : ℤ) = (M.b : ℤ) - M.d := by omega
    have hMdetZ : (M.a : ℤ) * M.d = (M.b : ℤ) * M.c + 1 := by exact_mod_cast hMdet
    have hMtrZ : (M.a : ℤ) + M.d = 3 * M.b := by exact_mod_cast hMtr
    have hZ : (M.b : ℤ) * (2 * M.b - u - M.c) = (u : ℤ) ^ 2 + 1 := by
      linear_combination hMdetZ - (M.d : ℤ) * hMtrZ - (2 * (M.b : ℤ) + u - M.d) * huZ
    have hnonneg : M.c ≤ 2 * M.b - u := by
      have hmb_pos : (0 : ℤ) < M.b := by omega
      have : (0 : ℤ) ≤ 2 * M.b - u - M.c := by
        by_contra hlt
        push Not at hlt
        have hneg : (M.b : ℤ) * (2 * M.b - u - M.c) < 0 := mul_neg_of_pos_of_neg hmb_pos hlt
        have hpos : (0 : ℤ) < (u : ℤ) ^ 2 + 1 := by positivity
        linarith
      omega
    zify [show u ≤ 2 * M.b by omega, hnonneg]
    linarith
  · -- L.d * M.b = L.b * M.d + R.b and u = M.b - M.d gives R.b ≡ u * L.b [MOD M.b]
    have hmodZ : (R.b : ℤ) ≡ (u : ℤ) * L.b [ZMOD M.b] := by
      rw [Int.modEq_iff_dvd]
      refine ⟨(L.b : ℤ) - (L.d : ℤ), ?_⟩
      have huZ : (u : ℤ) = (M.b : ℤ) - M.d := by omega
      have hrelLZ : (L.d : ℤ) * M.b = (L.b : ℤ) * M.d + R.b := by exact_mod_cast hrelL
      linear_combination (L.b : ℤ) * huZ + hrelLZ
    exact_mod_cast hmodZ

/-- Every normalized Markov triple `(x, y, z)` with `z ≥ 5` admits a characteristic root `u`. -/
theorem markov_exists_charRoot {x y z : ℕ} (h : IsMarkovTriple x y z) (hz : 5 ≤ z) :
    ∃ u : ℕ, IsCharRoot x y z u := by
  rcases markov_exists_cohn h hz with ⟨ps, hMb, hLR⟩
  have ⟨hu1, hu2, husq, hcong⟩ := cohn_node_charRoot (ps := ps)
  rw [hMb] at hu1 hu2 husq hcong
  refine ⟨z - (Mat2.mul (cohnFrom Mat2.cohnA Mat2.cohnB ps).1
      (cohnFrom Mat2.cohnA Mat2.cohnB ps).2).d, hu1, hu2, husq, ?_⟩
  rcases hLR with ⟨hLx, hRy⟩ | ⟨hLy, hRx⟩
  · right
    rwa [hLx, hRy] at hcong
  · left
    rwa [hLy, hRx] at hcong

/-- Any characteristic root of `(x, y, z)` is uniquely determined by the triple. -/
theorem markov_charRoot_unique {x y z u₁ u₂ : ℕ} (h : IsMarkovTriple x y z)
    (hu₁ : IsCharRoot x y z u₁) (hu₂ : IsCharRoot x y z u₂) : u₁ = u₂ := by
  have ⟨_, hxz, hyz⟩ := markov_pairwise_coprime h
  rcases hu₁ with ⟨h1pos, h1lt, h1sq, h1c⟩
  rcases hu₂ with ⟨h2pos, h2lt, h2sq, h2c⟩
  have cancel_mod : ∀ a b : ℕ, Nat.Coprime b z → a * b ≡ 0 [MOD z] → z ∣ a := by
    intro a b hbz hab
    rw [Nat.modEq_zero_iff_dvd] at hab
    exact hbz.symm.dvd_of_dvd_mul_right hab
  have eq_of_same : ∀ a b : ℕ, Nat.Coprime b z → a ≡ u₁ * b [MOD z] → a ≡ u₂ * b [MOD z] →
      u₁ = u₂ := by
    intro a b hbz h1 h2
    have hdiff : (z : ℤ) ∣ ((u₁ : ℤ) - u₂) * b := by
      have h1Z : ((a : ℤ)) ≡ (u₁ : ℤ) * b [ZMOD z] := by exact_mod_cast h1
      have h2Z : ((a : ℤ)) ≡ (u₂ : ℤ) * b [ZMOD z] := by exact_mod_cast h2
      have := Int.ModEq.sub h1Z.symm h2Z.symm
      rw [Int.modEq_iff_dvd] at this
      rcases this with ⟨k, hk⟩
      exact ⟨-k, by linarith⟩
    have hcpZ : IsCoprime (z : ℤ) (b : ℤ) := hbz.symm.isCoprime
    have hzd : (z : ℤ) ∣ (u₁ : ℤ) - u₂ := hcpZ.dvd_of_dvd_mul_right hdiff
    rcases hzd with ⟨k, hk⟩
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk
    omega
  have contra_of_opp : ∀ a b : ℕ, Nat.Coprime b z → a ≡ u₁ * b [MOD z] → b ≡ u₂ * a [MOD z] →
      False := by
    intro a b hbz h1 h2
    have hmul : b ≡ u₂ * (u₁ * b) [MOD z] := h2.trans (h1.mul_left u₂)
    have hzd : (z : ℤ) ∣ ((u₂ : ℤ) * u₁ - 1) * b := by
      have hZ : (b : ℤ) ≡ (u₂ : ℤ) * ((u₁ : ℤ) * b) [ZMOD z] := by exact_mod_cast hmul
      rw [Int.modEq_iff_dvd] at hZ
      rcases hZ with ⟨k, hk⟩
      exact ⟨k, by linarith⟩
    have hcpZ : IsCoprime (z : ℤ) (b : ℤ) := hbz.symm.isCoprime
    have h12 : (z : ℤ) ∣ (u₂ : ℤ) * u₁ - 1 := hcpZ.dvd_of_dvd_mul_right hzd
    have hsq1 : (z : ℤ) ∣ (u₁ : ℤ) ^ 2 + 1 := by
      exact_mod_cast (Nat.modEq_zero_iff_dvd.mp h1sq)
    have hsum : (z : ℤ) ∣ (u₁ : ℤ) + u₂ := by
      rcases h12 with ⟨k₁, hk₁⟩
      rcases hsq1 with ⟨k₂, hk₂⟩
      refine ⟨u₂ * k₂ - u₁ * k₁, ?_⟩
      nlinarith
    rcases hsum with ⟨k, hk⟩
    have : 1 ≤ k := by nlinarith
    nlinarith
  rcases h1c with h1xy | h1yx <;> rcases h2c with h2xy | h2yx
  · exact eq_of_same x y hyz h1xy h2xy
  · exact absurd (contra_of_opp x y hyz h1xy h2yx) id
  · exact absurd (contra_of_opp y x hxz h1yx h2xy) id
  · exact eq_of_same y x hxz h1yx h2yx

/-- **Charter Lemma 1 (Cohn–Ping-Pong Equivalence):** A Markov number `z ≥ 5` together
with its characteristic root `u ∈ (0, z/2)` uniquely determines the normalized Markov
triple `(x, y, z)`. -/
theorem markov_triple_unique_of_charRoot {x₁ y₁ x₂ y₂ z u : ℕ}
    (h₁ : IsMarkovTriple x₁ y₁ z) (h₂ : IsMarkovTriple x₂ y₂ z) (hz : 5 ≤ z)
    (hu₁ : IsCharRoot x₁ y₁ z u) (hu₂ : IsCharRoot x₂ y₂ z u) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  rcases markov_exists_cohn h₁ hz with ⟨ps₁, hMb₁, hLR₁⟩
  rcases markov_exists_cohn h₂ hz with ⟨ps₂, hMb₂, hLR₂⟩
  set L₁ := (cohnFrom Mat2.cohnA Mat2.cohnB ps₁).1
  set R₁ := (cohnFrom Mat2.cohnA Mat2.cohnB ps₁).2
  set M₁ := Mat2.mul L₁ R₁
  set L₂ := (cohnFrom Mat2.cohnA Mat2.cohnB ps₂).1
  set R₂ := (cohnFrom Mat2.cohnA Mat2.cohnB ps₂).2
  set M₂ := Mat2.mul L₂ R₂
  have hcr₁ : IsCharRoot x₁ y₁ z (z - M₁.d) := by
    have ⟨a1, a2, a3, a4⟩ := cohn_node_charRoot (ps := ps₁)
    rw [hMb₁] at a1 a2 a3 a4
    refine ⟨a1, a2, a3, ?_⟩
    rcases hLR₁ with ⟨hLx, hRy⟩ | ⟨hLy, hRx⟩
    · right; rwa [hLx, hRy] at a4
    · left; rwa [hLy, hRx] at a4
  have hcr₂ : IsCharRoot x₂ y₂ z (z - M₂.d) := by
    have ⟨a1, a2, a3, a4⟩ := cohn_node_charRoot (ps := ps₂)
    rw [hMb₂] at a1 a2 a3 a4
    refine ⟨a1, a2, a3, ?_⟩
    rcases hLR₂ with ⟨hLx, hRy⟩ | ⟨hLy, hRx⟩
    · right; rwa [hLx, hRy] at a4
    · left; rwa [hLy, hRx] at a4
  have hu_eq₁ : z - M₁.d = u := markov_charRoot_unique h₁ hcr₁ hu₁
  have hu_eq₂ : z - M₂.d = u := markov_charRoot_unique h₂ hcr₂ hu₂
  have hinv₁ := cohnFrom_inv ps₁
  have hinv₂ := cohnFrom_inv ps₂
  have ⟨hdet₁, _, _, _, hMd2₁, _, _⟩ := cohn_middle_relations hinv₁
  have ⟨hdet₂, _, _, _, hMd2₂, _, _⟩ := cohn_middle_relations hinv₂
  have htr₁ : M₁.tr = 3 * M₁.b := hinv₁.2.2.2.2.1
  have htr₂ : M₂.tr = 3 * M₂.b := hinv₂.2.2.2.2.1
  have hMd1_le : M₁.d ≤ z := by
    have : 2 * M₁.d < 2 * M₁.b := hMd2₁
    omega
  have hMd2_le : M₂.d ≤ z := by
    have : 2 * M₂.d < 2 * M₂.b := hMd2₂
    omega
  have hMeq : M₁ = M₂ := by
    have hb : M₁.b = M₂.b := hMb₁.trans hMb₂.symm
    have hd : M₁.d = M₂.d := by omega
    have ha : M₁.a = M₂.a := by
      unfold Mat2.tr at htr₁ htr₂
      omega
    have hc : M₁.c = M₂.c := by
      have h1 : M₁.a * M₁.d = M₁.b * M₁.c + 1 := hdet₁
      have h2 : M₂.a * M₂.d = M₂.b * M₂.c + 1 := hdet₂
      rw [ha, hb, hd] at h1
      have hmul : M₂.b * M₁.c = M₂.b * M₂.c := by omega
      exact Nat.mul_left_cancel (by omega : 0 < M₂.b) hmul
    exact Mat2.ext ha hb hc hd
  have hps : ps₁ = ps₂ := cohn_middle_injective hMeq
  have hLeq : L₁ = L₂ := by simp [L₁, L₂, hps]
  have hReq : R₁ = R₂ := by simp [R₁, R₂, hps]
  have ⟨_, hlt₁, _⟩ := markov_strict_of_ge_five h₁ hz
  have ⟨_, hlt₂, _⟩ := markov_strict_of_ge_five h₂ hz
  rw [hLeq, hReq] at hLR₁
  rcases hLR₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hLR₂ with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega

/-! ## 4. Nontrivial Coprime Unitary Split & Charter Corollary 1 (`p^k`, `2 p^k`) -/

/-- Bézout divisibility helper: `z ∣ a * b` always implies `z ∣ gcd(z, a) * gcd(z, b)`. -/
theorem dvd_gcd_mul_gcd_of_dvd_mul {z a b : ℕ} (h : z ∣ a * b) :
    z ∣ Nat.gcd z a * Nat.gcd z b := by
  have h1 : (Nat.gcd z a : ℤ) = (z : ℤ) * Nat.gcdA z a + (a : ℤ) * Nat.gcdB z a :=
    Nat.gcd_eq_gcd_ab z a
  have h2 : (Nat.gcd z b : ℤ) = (z : ℤ) * Nat.gcdA z b + (b : ℤ) * Nat.gcdB z b :=
    Nat.gcd_eq_gcd_ab z b
  rcases h with ⟨q, hq⟩
  have hZ : (z : ℤ) ∣ (Nat.gcd z a : ℤ) * (Nat.gcd z b : ℤ) := by
    refine ⟨(z : ℤ) * Nat.gcdA z a * Nat.gcdA z b +
            (b : ℤ) * Nat.gcdA z a * Nat.gcdB z b +
            (a : ℤ) * Nat.gcdB z a * Nat.gcdA z b +
            (q : ℤ) * Nat.gcdB z a * Nat.gcdB z b, ?_⟩
    have hqZ : (a : ℤ) * b = (z : ℤ) * q := by exact_mod_cast hq
    rw [h1, h2]
    linear_combination (Nat.gcdB z a * Nat.gcdB z b) * hqZ
  exact_mod_cast hZ

private theorem odd_of_two_dvd_sq_add_one {u : ℕ} (h : 2 ∣ u ^ 2 + 1) : u % 2 = 1 := by
  rcases Nat.even_or_odd u with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rcases h with ⟨m, hm⟩
    have : (k + k) ^ 2 = 4 * k ^ 2 := by ring
    omega
  · omega

private theorem gcd_two_mul_of_odd {zt d : ℕ} (h : zt % 2 = 1) :
    Nat.gcd zt (2 * d) = Nat.gcd zt d := by
  refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd (Nat.gcd_dvd_left zt d)
    (dvd_mul_of_dvd_right (Nat.gcd_dvd_right zt d) 2))
  have h1 : Nat.gcd zt (2 * d) ∣ zt := Nat.gcd_dvd_left zt (2 * d)
  have h2 : Nat.gcd zt (2 * d) ∣ 2 * d := Nat.gcd_dvd_right zt (2 * d)
  have hcp : Nat.Coprime (Nat.gcd zt (2 * d)) 2 := by
    rw [Nat.coprime_comm]
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (fun h2g => by
      have : 2 ∣ zt := dvd_trans h2g h1
      omega)
  exact Nat.dvd_gcd h1 (hcp.dvd_of_dvd_mul_left h2)

/-- Two distinct normalized Markov triples sharing maximum `z` force `z ≥ 5`, distinct
characteristic roots `u₁ ≠ u₂`, and a nontrivial coprime unitary split `R * S = oddPart2 z`. -/
theorem markov_collision_unitary_split {x₁ y₁ x₂ y₂ z : ℕ}
    (h₁ : IsMarkovTriple x₁ y₁ z) (h₂ : IsMarkovTriple x₂ y₂ z)
    (hne : (x₁, y₁) ≠ (x₂, y₂)) :
    5 ≤ z ∧
    ∃ u₁ u₂ : ℕ,
      IsCharRoot x₁ y₁ z u₁ ∧ IsCharRoot x₂ y₂ z u₂ ∧ u₁ ≠ u₂ ∧
      let zt := oddPart2 z
      let R := Nat.gcd zt (Int.natAbs ((u₁ : ℤ) - u₂))
      let S := Nat.gcd zt (u₁ + u₂)
      R * S = zt ∧ Nat.Coprime R S ∧ 1 < R ∧ 1 < S := by
  have hz5 : 5 ≤ z := by
    have hzpos := (markov_pos h₁).2.2
    by_contra hlt
    have : z = 1 ∨ z = 2 := by
      have : z ≤ 2 := by
        by_contra hgt2
        exact hlt (markov_ge_five_of_gt_two h₁ (by omega))
      omega
    rcases this with rfl | rfl
    · rcases markov_eq_one_iff.mp h₁ with ⟨rfl, rfl⟩
      rcases markov_eq_one_iff.mp h₂ with ⟨rfl, rfl⟩
      exact hne rfl
    · rcases markov_eq_two_iff.mp h₁ with ⟨rfl, rfl⟩
      rcases markov_eq_two_iff.mp h₂ with ⟨rfl, rfl⟩
      exact hne rfl
  refine ⟨hz5, ?_⟩
  rcases markov_exists_charRoot h₁ hz5 with ⟨u₁, hu₁⟩
  rcases markov_exists_charRoot h₂ hz5 with ⟨u₂, hu₂⟩
  have hune : u₁ ≠ u₂ := by
    rintro rfl
    have ⟨hx, hy⟩ := markov_triple_unique_of_charRoot h₁ h₂ hz5 hu₁ hu₂
    exact hne (Prod.ext hx hy)
  refine ⟨u₁, u₂, hu₁, hu₂, hune, ?_⟩
  set zt := oddPart2 z
  set D := Int.natAbs ((u₁ : ℤ) - u₂)
  set R := Nat.gcd zt D
  set S := Nat.gcd zt (u₁ + u₂)
  have ⟨hzt_odd, hzt_mul⟩ := oddPart2_odd_and_mul ⟨x₁, y₁, h₁⟩
  have hzt_dvd_z : zt ∣ z := ⟨if z % 2 = 0 then 2 else 1, by linarith⟩
  have h1sq : z ∣ u₁ ^ 2 + 1 := Nat.modEq_zero_iff_dvd.mp hu₁.2.2.1
  have h2sq : z ∣ u₂ ^ 2 + 1 := Nat.modEq_zero_iff_dvd.mp hu₂.2.2.1
  have hcopRS : Nat.Coprime R S := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    have hp := Nat.minFac_prime hne1
    set p := (Nat.gcd R S).minFac
    have hpRS : p ∣ Nat.gcd R S := Nat.minFac_dvd _
    have hpR : p ∣ R := dvd_trans hpRS (Nat.gcd_dvd_left R S)
    have hpS : p ∣ S := dvd_trans hpRS (Nat.gcd_dvd_right R S)
    have hpzt : p ∣ zt := dvd_trans hpR (Nat.gcd_dvd_left zt D)
    have hpD : p ∣ D := dvd_trans hpR (Nat.gcd_dvd_right zt D)
    have hpSum : p ∣ u₁ + u₂ := dvd_trans hpS (Nat.gcd_dvd_right zt (u₁ + u₂))
    have hp_ne2 : p ≠ 2 := by
      intro hp2
      rw [hp2] at hpzt
      omega
    have hp_diffZ : (p : ℤ) ∣ (u₁ : ℤ) - u₂ := by
      have hpD' : p ∣ Int.natAbs ((u₁ : ℤ) - u₂) := hpD
      exact Int.dvd_natAbs.mp (by exact_mod_cast hpD')
    have hp_sumZ : (p : ℤ) ∣ (u₁ : ℤ) + u₂ := by exact_mod_cast hpSum
    have hp_2u1Z : (p : ℤ) ∣ 2 * (u₁ : ℤ) := by
      have : 2 * (u₁ : ℤ) = ((u₁ : ℤ) + u₂) + ((u₁ : ℤ) - u₂) := by ring
      rw [this]
      exact dvd_add hp_sumZ hp_diffZ
    have hp_2u1 : p ∣ 2 * u₁ := by exact_mod_cast hp_2u1Z
    have hp_u1 : p ∣ u₁ := (hp.dvd_mul.mp hp_2u1).resolve_left (fun h2 => hp_ne2 (by
      have := Nat.le_of_dvd (by omega) h2
      have := hp.two_le
      omega))
    have hpz : p ∣ z := dvd_trans hpzt hzt_dvd_z
    have hp_sq1 : p ∣ u₁ ^ 2 + 1 := dvd_trans hpz h1sq
    have hp_sq : p ∣ u₁ ^ 2 := dvd_pow hp_u1 (by omega)
    have hp1 : p ∣ 1 := (Nat.dvd_add_right hp_sq).mp hp_sq1
    exact hp.not_dvd_one hp1
  have hzt_dvd_prod : zt ∣ D * (u₁ + u₂) := by
    have hZ : (zt : ℤ) ∣ ((u₁ : ℤ) - u₂) * ((u₁ : ℤ) + u₂) := by
      have h1Z : (zt : ℤ) ∣ (u₁ : ℤ) ^ 2 + 1 := by exact_mod_cast dvd_trans hzt_dvd_z h1sq
      have h2Z : (zt : ℤ) ∣ (u₂ : ℤ) ^ 2 + 1 := by exact_mod_cast dvd_trans hzt_dvd_z h2sq
      have : ((u₁ : ℤ) - u₂) * ((u₁ : ℤ) + u₂) = ((u₁ : ℤ) ^ 2 + 1) - ((u₂ : ℤ) ^ 2 + 1) := by ring
      rw [this]
      exact dvd_sub h1Z h2Z
    have hnat : zt ∣ Int.natAbs (((u₁ : ℤ) - u₂) * ((u₁ : ℤ) + u₂)) := by
      exact_mod_cast Int.dvd_natAbs.mpr hZ
    rw [Int.natAbs_mul] at hnat
    have hsumAbs : Int.natAbs ((u₁ : ℤ) + u₂) = u₁ + u₂ := by omega
    rw [hsumAbs] at hnat
    exact hnat
  have hRS_eq : R * S = zt := by
    refine Nat.dvd_antisymm ?_ (dvd_gcd_mul_gcd_of_dvd_mul hzt_dvd_prod)
    exact hcopRS.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left zt D) (Nat.gcd_dvd_left zt (u₁ + u₂))
  have hDpos : 0 < D := by
    simp only [D]
    omega
  have hSumpos : 0 < u₁ + u₂ := by
    have := hu₁.1
    omega
  have hRlt : R < zt := by
    by_cases hev : z % 2 = 0
    · have h2z : 2 ∣ z := Nat.dvd_of_mod_eq_zero hev
      have h2u1 : u₁ % 2 = 1 := odd_of_two_dvd_sq_add_one (dvd_trans h2z h1sq)
      have h2u2 : u₂ % 2 = 1 := odd_of_two_dvd_sq_add_one (dvd_trans h2z h2sq)
      have hDeven : 2 ∣ D := by
        have h2Z : (2 : ℤ) ∣ (u₁ : ℤ) - u₂ := Int.dvd_of_emod_eq_zero (by omega)
        have h2abs : (2 : ℤ) ∣ ((Int.natAbs ((u₁ : ℤ) - u₂) : ℕ) : ℤ) := Int.dvd_natAbs.mpr h2Z
        have h2nat : 2 ∣ Int.natAbs ((u₁ : ℤ) - u₂) := by exact_mod_cast h2abs
        exact h2nat
      rcases hDeven with ⟨d', hd'⟩
      have hd'pos : 0 < d' := by omega
      have hd'lt : d' < zt := by
        have h1lt := hu₁.2.1
        have h2lt := hu₂.2.1
        have : D < u₁ + u₂ := by simp only [D]; omega
        have : z = 2 * zt := by simp [hev] at hzt_mul; linarith
        omega
      have hReq : R = Nat.gcd zt d' := by
        show Nat.gcd zt D = Nat.gcd zt d'
        rw [hd']
        exact gcd_two_mul_of_odd hzt_odd
      rw [hReq]
      exact lt_of_le_of_lt (Nat.gcd_le_right zt hd'pos) hd'lt
    · have hzteq : zt = z := by simp [hev] at hzt_mul; linarith
      have hDlt : D < zt := by
        have h1lt := hu₁.2.1
        have h2lt := hu₂.2.1
        simp only [D]
        omega
      exact lt_of_le_of_lt (Nat.gcd_le_right zt hDpos) hDlt
  have hSlt : S < zt := by
    by_cases hev : z % 2 = 0
    · have h2z : 2 ∣ z := Nat.dvd_of_mod_eq_zero hev
      have h2u1 : u₁ % 2 = 1 := odd_of_two_dvd_sq_add_one (dvd_trans h2z h1sq)
      have h2u2 : u₂ % 2 = 1 := odd_of_two_dvd_sq_add_one (dvd_trans h2z h2sq)
      have hSeven : 2 ∣ u₁ + u₂ := ⟨(u₁ + u₂) / 2, by omega⟩
      rcases hSeven with ⟨s', hs'⟩
      have hs'pos : 0 < s' := by omega
      have hs'lt : s' < zt := by
        have h1lt := hu₁.2.1
        have h2lt := hu₂.2.1
        have : z = 2 * zt := by simp [hev] at hzt_mul; linarith
        omega
      have hSeq : S = Nat.gcd zt s' := by
        show Nat.gcd zt (u₁ + u₂) = Nat.gcd zt s'
        rw [hs']
        exact gcd_two_mul_of_odd hzt_odd
      rw [hSeq]
      exact lt_of_le_of_lt (Nat.gcd_le_right zt hs'pos) hs'lt
    · have hzteq : zt = z := by simp [hev] at hzt_mul; linarith
      have hSumlt : u₁ + u₂ < zt := by
        have h1lt := hu₁.2.1
        have h2lt := hu₂.2.1
        omega
      exact lt_of_le_of_lt (Nat.gcd_le_right zt hSumpos) hSumlt
  have hRgt1 : 1 < R := by
    by_contra hle1
    have : R = 0 ∨ R = 1 := by omega
    rcases this with h0 | h1
    · rw [h0, zero_mul] at hRS_eq; omega
    · rw [h1, one_mul] at hRS_eq; omega
  have hSgt1 : 1 < S := by
    by_contra hle1
    have : S = 0 ∨ S = 1 := by omega
    rcases this with h0 | h1
    · rw [h0, mul_zero] at hRS_eq; omega
    · rw [h1, mul_one] at hRS_eq; omega
  exact ⟨hRS_eq, hcopRS, hRgt1, hSgt1⟩

/-- A prime power admits no nontrivial coprime factorization `R * S = p^k` (`R > 1, S > 1`). -/
theorem no_nontrivial_coprime_split_prime_pow {p k R S : ℕ} (hp : Nat.Prime p)
    (hmul : R * S = p ^ k) (hcop : Nat.Coprime R S) (hR : 1 < R) (hS : 1 < S) : False := by
  have hqR := Nat.minFac_prime (by omega : R ≠ 1)
  have hqR_dvd_pk : R.minFac ∣ p ^ k := by
    rw [← hmul]
    exact dvd_mul_of_dvd_left (Nat.minFac_dvd R) S
  have hqR_eq : R.minFac = p := (Nat.prime_dvd_prime_iff_eq hqR hp).mp (hqR.dvd_of_dvd_pow hqR_dvd_pk)
  have hpR : p ∣ R := hqR_eq ▸ Nat.minFac_dvd R
  have hqS := Nat.minFac_prime (by omega : S ≠ 1)
  have hqS_dvd_pk : S.minFac ∣ p ^ k := by
    rw [← hmul]
    exact dvd_mul_of_dvd_right (Nat.minFac_dvd S) R
  have hqS_eq : S.minFac = p := (Nat.prime_dvd_prime_iff_eq hqS hp).mp (hqS.dvd_of_dvd_pow hqS_dvd_pk)
  have hpS : p ∣ S := hqS_eq ▸ Nat.minFac_dvd S
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpR hpS)

/-- **Charter Corollary 1 (Odd Prime Powers):** Every Markov number of the form `z = p^k`
(`p` prime, `k ≥ 0`) is unconditionally unique. -/
theorem markov_unique_prime_pow {p k : ℕ} (hp : Nat.Prime p) :
    IsUniqueMarkov (p ^ k) := by
  intro x₁ y₁ x₂ y₂ h₁ h₂
  by_contra hne
  have hpair : (x₁, y₁) ≠ (x₂, y₂) := fun h => hne ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  rcases markov_collision_unitary_split h₁ h₂ hpair with
    ⟨hz5, u₁, u₂, _, _, _, hRS, hcop, hR, hS⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    have h4 : 4 ∣ 2 ^ k := by
      have hk2 : 2 ≤ k := by
        by_contra hlt
        interval_cases k <;> norm_num at hz5
      refine ⟨2 ^ (k - 2), ?_⟩
      calc
        2 ^ k = 2 ^ (2 + (k - 2)) := by congr 1; omega
        _ = 4 * 2 ^ (k - 2) := by rw [pow_add]; norm_num
    exact markov_number_not_dvd_four ⟨x₁, y₁, h₁⟩ h4
  have hodd : p ^ k % 2 = 1 := Nat.odd_iff.mp ((hp.odd_of_ne_two hp2).pow)
  have hzt : oddPart2 (p ^ k) = p ^ k := by
    unfold oddPart2
    simp [hodd]
  rw [hzt] at hRS hcop hR hS
  exact no_nontrivial_coprime_split_prime_pow hp hRS hcop hR hS

/-- **Charter Corollary 1 (Twice Prime Powers):** Every Markov number of the form
`z = 2 * p^k` (`p` prime, `k ≥ 0`) is unconditionally unique. -/
theorem markov_unique_two_mul_prime_pow {p k : ℕ} (hp : Nat.Prime p) :
    IsUniqueMarkov (2 * p ^ k) := by
  intro x₁ y₁ x₂ y₂ h₁ h₂
  by_contra hne
  have hpair : (x₁, y₁) ≠ (x₂, y₂) := fun h => hne ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  rcases markov_collision_unitary_split h₁ h₂ hpair with
    ⟨_, u₁, u₂, _, _, _, hRS, hcop, hR, hS⟩
  have hzt : oddPart2 (2 * p ^ k) = p ^ k := by
    unfold oddPart2
    simp
  rw [hzt] at hRS hcop hR hS
  exact no_nontrivial_coprime_split_prime_pow hp hRS hcop hR hS

end MarkovUnicity
