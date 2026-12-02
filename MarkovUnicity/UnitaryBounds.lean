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
# Unitary Collision Bounds & Cofactor Unicity (`MarkovUnicity.UnitaryBounds`)

Formalizes Theorem 1 and Corollary 1.1 of Pod 19 (`markov-unicity`):
1. Hensel lifting modulo `oddPart2 z ^ 2` and the exact `S^2` divisibilities
   `a₁ b₂ + a₂ b₁ - 3 z b₁ b₂ ≡ 0 [ZMOD S^2]` and `a₁ a₂ - b₁ b₂ ≡ 0 [ZMOD S^2]`;
2. Norm multiplicativity in `ℤ[ω]` (`ω^2 - 3 z ω + 1 = 0`), `2`-adic parity
   (`4 ∣ U', W'` for even `z`), non-vanishing and `R^2`-indivisibility, and
   elementary Vieta descent yielding `R^4 = X₀^2 + 3 z r X₀ + r^2` (`X₀, r ≥ 1`);
3. Mod-48 / Mod-96 residue-class sharpening (`min(R, S)^4 ≥ 27 z + 82` odd, with
   `(72, 73)` and `(63, 58)` residue refinements, and `min(R, S)^4 ≥ 18 z + 13` even);
4. Parameterized Corollary 1.1: `MarkovUniqueUpTo (10^300)` implies unicity of
   every odd `c * p^k` and even `2 * c * p^k` (`p` odd prime, `k ≥ 1`, `1 ≤ c ≤ 2 * 10^75`).
-/

/-! ## 1. Hensel Lifting & Exact `S^2` Divisibilities -/

/-- Norm form `N(U - W ω̄) = U^2 - 3 z U W + W^2` in `ℤ[ω]` (`ω^2 - 3 z ω + 1 = 0`). -/
def omegaNorm (z U W : ℤ) : ℤ :=
  U ^ 2 - 3 * z * U * W + W ^ 2

/-- Multiplicativity of the `ℤ[ω]` norm:
`N((a₁ - b₁ ω̄)(a₂ - b₂ ω̄)) = N(a₁ - b₁ ω̄) · N(a₂ - b₂ ω̄)`. -/
theorem omegaNorm_mul (z a₁ b₁ a₂ b₂ : ℤ) :
    omegaNorm z (a₁ * a₂ - b₁ * b₂) (a₁ * b₂ + a₂ * b₁ - 3 * z * b₁ * b₂) =
      omegaNorm z a₁ b₁ * omegaNorm z a₂ b₂ := by
  unfold omegaNorm
  ring

/-- Hensel lift modulo `oddPart2 z ^ 2`: for any ordered permutation `(a, b)` of a
Markov triple `(x, y, z)` and modular inverse `b_inv` of `b` mod `z̃^2`,
`t = a * b_inv` satisfies `t^2 - 3 z t + 1 ≡ 0 [ZMOD z̃^2]`. -/
theorem markov_hensel_quad {a b z : ℕ} {b_inv : ℤ}
    (heq : a ^ 2 + b ^ 2 + z ^ 2 = 3 * a * b * z)
    (hzt_dvd : oddPart2 z ∣ z)
    (hinv : (b : ℤ) * b_inv ≡ 1 [ZMOD (oddPart2 z : ℤ) ^ 2]) :
    let t : ℤ := (a : ℤ) * b_inv
    t ^ 2 - 3 * (z : ℤ) * t + 1 ≡ 0 [ZMOD (oddPart2 z : ℤ) ^ 2] := by
  intro t
  set m : ℤ := (oddPart2 z : ℤ) ^ 2
  have hz2 : m ∣ (z : ℤ) ^ 2 := by
    have hZ : (oddPart2 z : ℤ) ∣ (z : ℤ) := by exact_mod_cast hzt_dvd
    exact pow_dvd_pow_of_dvd hZ 2
  have h0 : ((a : ℤ) ^ 2 - 3 * (z : ℤ) * (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2) ≡ 0 [ZMOD m] := by
    rw [Int.modEq_zero_iff_dvd]
    have hZ : (a : ℤ) ^ 2 - 3 * (z : ℤ) * (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2 = -((z : ℤ) ^ 2) := by
      have : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (z : ℤ) ^ 2 = 3 * (a : ℤ) * (b : ℤ) * (z : ℤ) := by
        exact_mod_cast heq
      linarith
    rw [hZ]
    exact dvd_neg.mpr hz2
  have hmul := h0.mul_right (b_inv ^ 2)
  have hbi2 : ((b : ℤ) * b_inv) ^ 2 ≡ 1 ^ 2 [ZMOD m] := hinv.pow 2
  have hbi1 : (b : ℤ) * b_inv ≡ 1 [ZMOD m] := hinv
  have hrewrite :
      ((a : ℤ) ^ 2 - 3 * (z : ℤ) * (a : ℤ) * (b : ℤ) + (b : ℤ) ^ 2) * b_inv ^ 2 =
        t ^ 2 - 3 * (z : ℤ) * t * ((b : ℤ) * b_inv) + ((b : ℤ) * b_inv) ^ 2 := by
    dsimp [t]; ring
  rw [hrewrite, zero_mul] at hmul
  have hstep :
      t ^ 2 - 3 * (z : ℤ) * t * ((b : ℤ) * b_inv) + ((b : ℤ) * b_inv) ^ 2 ≡
        t ^ 2 - 3 * (z : ℤ) * t * 1 + 1 ^ 2 [ZMOD m] :=
    (Int.ModEq.sub (Int.ModEq.refl (t ^ 2)) (hbi1.mul_left (3 * (z : ℤ) * t))).add hbi2
  simpa using hstep.symm.trans hmul

/-- Orienting a normalized Markov triple `(x, y, z)` into `(a, b)` so that
`a ≡ u * b [ZMOD z]` for its characteristic root `u`. -/
theorem exists_markov_ordered_charRoot {x y z u : ℕ} (hu : IsCharRoot x y z u) :
    ∃ a b : ℕ, ((a = x ∧ b = y) ∨ (a = y ∧ b = x)) ∧ (a : ℤ) ≡ (u : ℤ) * b [ZMOD z] := by
  rcases hu.2.2.2 with hxy | hyx
  · exact ⟨x, y, Or.inl ⟨rfl, rfl⟩, by exact_mod_cast hxy⟩
  · exact ⟨y, x, Or.inr ⟨rfl, rfl⟩, by exact_mod_cast hyx⟩

/-- Exact `S^2` divisibilities for a collision with odd unitary divisor `S ∣ oddPart2 z`
satisfying `S ∣ v₁ + v₂`:
`S^2 ∣ (a₁ b₂ + a₂ b₁ - 3 z b₁ b₂)` and `S^2 ∣ (a₁ a₂ - b₁ b₂)`. -/
theorem collision_sq_congruences {a₁ b₁ a₂ b₂ z S : ℕ} {v₁ v₂ : ℤ}
    (heq₁ : a₁ ^ 2 + b₁ ^ 2 + z ^ 2 = 3 * a₁ * b₁ * z)
    (heq₂ : a₂ ^ 2 + b₂ ^ 2 + z ^ 2 = 3 * a₂ * b₂ * z)
    (hb₁z : Nat.Coprime b₁ z) (hb₂z : Nat.Coprime b₂ z)
    (hS_odd : S % 2 = 1) (hS_dvd : S ∣ z)
    (hv₁_sq : (z : ℤ) ∣ v₁ ^ 2 + 1)
    (ha₁ : (a₁ : ℤ) ≡ v₁ * b₁ [ZMOD z])
    (ha₂ : (a₂ : ℤ) ≡ v₂ * b₂ [ZMOD z])
    (hS_sum : (S : ℤ) ∣ v₁ + v₂) :
    (S : ℤ) ^ 2 ∣ (a₁ : ℤ) * b₂ + a₂ * b₁ - 3 * z * b₁ * b₂ ∧
    (S : ℤ) ^ 2 ∣ (a₁ : ℤ) * a₂ - b₁ * b₂ := by
  have hSZ : (S : ℤ) ∣ (z : ℤ) := by exact_mod_cast hS_dvd
  have hS2z2 : (S : ℤ) ^ 2 ∣ (z : ℤ) ^ 2 := pow_dvd_pow_of_dvd hSZ 2
  have hq₁ : (a₁ : ℤ) ^ 2 - 3 * z * a₁ * b₁ + b₁ ^ 2 = -((z : ℤ) ^ 2) := by
    have : (a₁ : ℤ) ^ 2 + b₁ ^ 2 + z ^ 2 = 3 * a₁ * b₁ * z := by exact_mod_cast heq₁
    linarith
  have hq₂ : (a₂ : ℤ) ^ 2 - 3 * z * a₂ * b₂ + b₂ ^ 2 = -((z : ℤ) ^ 2) := by
    have : (a₂ : ℤ) ^ 2 + b₂ ^ 2 + z ^ 2 = 3 * a₂ * b₂ * z := by exact_mod_cast heq₂
    linarith
  have hfactor :
      ((a₁ : ℤ) * b₂ - a₂ * b₁) * ((a₁ : ℤ) * b₂ + a₂ * b₁ - 3 * z * b₁ * b₂) =
        (z : ℤ) ^ 2 * ((b₁ : ℤ) ^ 2 - b₂ ^ 2) := by
    linear_combination (b₂ : ℤ) ^ 2 * hq₁ - (b₁ : ℤ) ^ 2 * hq₂
  have hS2_prod : (S : ℤ) ^ 2 ∣
      ((a₁ : ℤ) * b₂ - a₂ * b₁) * ((a₁ : ℤ) * b₂ + a₂ * b₁ - 3 * z * b₁ * b₂) := by
    rw [hfactor]
    exact dvd_mul_of_dvd_left hS2z2 _
  -- Coprimality of (a₁ b₂ - a₂ b₁) and S
  have hcp_b₁ : IsCoprime (b₁ : ℤ) (S : ℤ) :=
    (hb₁z.coprime_dvd_right hS_dvd).isCoprime
  have hcp_b₂ : IsCoprime (b₂ : ℤ) (S : ℤ) :=
    (hb₂z.coprime_dvd_right hS_dvd).isCoprime
  have hcp_2 : IsCoprime (2 : ℤ) (S : ℤ) := by
    have h2S : Nat.Coprime 2 S := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
    exact h2S.isCoprime
  have hcp_v₁ : IsCoprime v₁ (S : ℤ) := by
    rcases dvd_trans hSZ hv₁_sq with ⟨k, hk⟩
    exact ⟨-v₁, k, by linarith⟩
  have hmod_diff : (a₁ : ℤ) * b₂ - a₂ * b₁ ≡ 2 * v₁ * b₁ * b₂ [ZMOD S] := by
    have ha₁S : (a₁ : ℤ) ≡ v₁ * b₁ [ZMOD S] := Int.ModEq.of_dvd hSZ ha₁
    have ha₂S : (a₂ : ℤ) ≡ v₂ * b₂ [ZMOD S] := Int.ModEq.of_dvd hSZ ha₂
    have hv₂S : v₂ ≡ -v₁ [ZMOD S] := by
      rw [Int.modEq_iff_dvd]
      rcases hS_sum with ⟨k, hk⟩
      exact ⟨-k, by linarith⟩
    have h1 := ha₁S.mul_right (b₂ : ℤ)
    have h2 := (ha₂S.trans (hv₂S.mul_right (b₂ : ℤ))).mul_right (b₁ : ℤ)
    have hsub := h1.sub h2
    have hring : v₁ * b₁ * b₂ - -v₁ * b₂ * b₁ = 2 * v₁ * b₁ * b₂ := by ring
    rwa [hring] at hsub
  have hcp_rhs : IsCoprime (2 * v₁ * (b₁ : ℤ) * (b₂ : ℤ)) (S : ℤ) :=
    ((hcp_2.mul_left hcp_v₁).mul_left hcp_b₁).mul_left hcp_b₂
  have hcp_diff : IsCoprime ((a₁ : ℤ) * b₂ - a₂ * b₁) (S : ℤ) := by
    rcases hcp_rhs with ⟨x, y, hxy⟩
    rw [Int.modEq_iff_dvd] at hmod_diff
    rcases hmod_diff with ⟨q, hq⟩
    refine ⟨x, y + x * q, ?_⟩
    linear_combination hxy - x * hq
  have hS2_Q : (S : ℤ) ^ 2 ∣ (a₁ : ℤ) * b₂ + a₂ * b₁ - 3 * z * b₁ * b₂ :=
    (hcp_diff.pow_right (n := 2)).symm.dvd_of_dvd_mul_left hS2_prod
  -- Second divisibility: S^2 ∣ (a₁ a₂ - b₁ b₂)
  have hrelP :
      (b₁ : ℤ) * b₂ * ((a₁ : ℤ) * a₂ - b₁ * b₂) =
        a₂ * b₁ * ((a₁ : ℤ) * b₂ + a₂ * b₁ - 3 * z * b₁ * b₂) -
          (b₁ : ℤ) ^ 2 * ((a₂ : ℤ) ^ 2 - 3 * z * a₂ * b₂ + b₂ ^ 2) := by
    ring
  have hS2_bP : (S : ℤ) ^ 2 ∣ (b₁ : ℤ) * b₂ * ((a₁ : ℤ) * a₂ - b₁ * b₂) := by
    rw [hrelP, hq₂]
    exact dvd_sub (dvd_mul_of_dvd_right hS2_Q _) (dvd_mul_of_dvd_right (dvd_neg.mpr hS2z2) _)
  have hcp_b12 : IsCoprime ((b₁ : ℤ) * b₂) ((S : ℤ) ^ 2) :=
    (hcp_b₁.mul_left hcp_b₂).pow_right
  have hS2_P : (S : ℤ) ^ 2 ∣ (a₁ : ℤ) * a₂ - b₁ * b₂ :=
    hcp_b12.symm.dvd_of_dvd_mul_left hS2_bP
  exact ⟨hS2_Q, hS2_P⟩

/-! ## 2. Reduced Norm Equation in `ℤ[ω]` & Elementary Vieta Descent -/

/-- Reduced norm equation `U^2 - 3 z U W + W^2 = R^4` with `U ≠ 0`, `W ≠ 0`,
and `¬ (R^2 ∣ U ∧ R^2 ∣ W)`, incorporating the `2`-adic factor of `4` when `z` is even. -/
theorem collision_reduced_norm {a₁ b₁ a₂ b₂ z R S : ℕ} {v₁ v₂ : ℤ}
    (ha₁_pos : 0 < a₁) (hb₁_pos : 0 < b₁) (ha₂_pos : 0 < a₂) (hb₂_pos : 0 < b₂)
    (ha₁_lt : a₁ < z) (hb₁_lt : b₁ < z) (ha₂_lt : a₂ < z) (hb₂_lt : b₂ < z)
    (heq₁ : a₁ ^ 2 + b₁ ^ 2 + z ^ 2 = 3 * a₁ * b₁ * z)
    (heq₂ : a₂ ^ 2 + b₂ ^ 2 + z ^ 2 = 3 * a₂ * b₂ * z)
    (hcp₁ : Nat.Coprime a₁ b₁) (hcp₂ : Nat.Coprime a₂ b₂)
    (hb₁z : Nat.Coprime b₁ z) (hb₂z : Nat.Coprime b₂ z)
    (hneq_swap : a₁ ≠ b₂ ∨ b₁ ≠ a₂)
    (hz_odd_mul : oddPart2 z % 2 = 1 ∧ (if z % 2 = 0 then 2 else 1) * oddPart2 z = z)
    (heven_mod : 2 ∣ z → a₁ % 4 = 1 ∧ b₁ % 4 = 1 ∧ a₂ % 4 = 1 ∧ b₂ % 4 = 1 ∧ z % 32 = 2)
    (hRS : R * S = oddPart2 z) (hS1 : 1 < S)
    (hv₁_sq : (z : ℤ) ∣ v₁ ^ 2 + 1)
    (ha₁_mod : (a₁ : ℤ) ≡ v₁ * b₁ [ZMOD z])
    (ha₂_mod : (a₂ : ℤ) ≡ v₂ * b₂ [ZMOD z])
    (hS_sum : (S : ℤ) ∣ v₁ + v₂) :
    ∃ U W : ℤ, omegaNorm z U W = (R : ℤ) ^ 4 ∧ U ≠ 0 ∧ W ≠ 0 ∧
      ¬ ((R : ℤ) ^ 2 ∣ U ∧ (R : ℤ) ^ 2 ∣ W) := by
  have hS_odd : S % 2 = 1 := by
    by_contra h
    have h2S : 2 ∣ S := Nat.dvd_of_mod_eq_zero (by omega)
    have h2zt : 2 ∣ oddPart2 z := hRS ▸ dvd_mul_of_dvd_right h2S R
    have := hz_odd_mul.1
    omega
  have hS_dvd_zt : S ∣ oddPart2 z := ⟨R, by rw [mul_comm, hRS]⟩
  have hzt_dvd_z : oddPart2 z ∣ z := ⟨if z % 2 = 0 then 2 else 1, by linarith [hz_odd_mul.2]⟩
  have hS_dvd_z : S ∣ z := dvd_trans hS_dvd_zt hzt_dvd_z
  have ⟨hS2_Q, hS2_P⟩ := collision_sq_congruences heq₁ heq₂ hb₁z hb₂z hS_odd hS_dvd_z
    hv₁_sq ha₁_mod ha₂_mod hS_sum
  set P : ℤ := (a₁ : ℤ) * a₂ - b₁ * b₂
  set Q : ℤ := (a₁ : ℤ) * b₂ + a₂ * b₁ - 3 * z * b₁ * b₂
  have hnormPQ : omegaNorm z P Q = (z : ℤ) ^ 4 := by
    have hm := omegaNorm_mul (z : ℤ) a₁ b₁ a₂ b₂
    have h1 : omegaNorm (z : ℤ) a₁ b₁ = -((z : ℤ) ^ 2) := by
      unfold omegaNorm
      have : (a₁ : ℤ) ^ 2 + b₁ ^ 2 + z ^ 2 = 3 * a₁ * b₁ * z := by exact_mod_cast heq₁
      linarith
    have h2 : omegaNorm (z : ℤ) a₂ b₂ = -((z : ℤ) ^ 2) := by
      unfold omegaNorm
      have : (a₂ : ℤ) ^ 2 + b₂ ^ 2 + z ^ 2 = 3 * a₂ * b₂ * z := by exact_mod_cast heq₂
      linarith
    rw [h1, h2] at hm
    dsimp [P, Q]
    rw [hm]
    ring
  -- Non-vanishing of P and Q, and z^2 ∤ P
  have hP_ne : P ≠ 0 := by
    intro h0
    have heq : a₁ * a₂ = b₁ * b₂ := by
      have : (a₁ : ℤ) * a₂ = b₁ * b₂ := by linarith
      exact_mod_cast this
    have ha₁_dvd : a₁ ∣ b₂ := hcp₁.dvd_of_dvd_mul_left ⟨a₂, heq.symm⟩
    have hb₂_dvd : b₂ ∣ a₁ :=
      hcp₂.symm.dvd_of_dvd_mul_right ⟨b₁, by rw [mul_comm b₂ b₁]; exact heq⟩
    have ha₁_eq : a₁ = b₂ := Nat.dvd_antisymm ha₁_dvd hb₂_dvd
    have hb₁_eq : b₁ = a₂ := by
      rw [ha₁_eq, mul_comm b₁ b₂] at heq
      exact (Nat.mul_left_cancel hb₂_pos heq).symm
    rcases hneq_swap with h | h
    · exact h ha₁_eq
    · exact h hb₁_eq
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have hz_pos_nat : 0 < z := lt_trans ha₁_pos ha₁_lt
    have h1a : (a₁ : ℤ) * b₂ < (z : ℤ) * b₂ :=
      mul_lt_mul_of_pos_right (by exact_mod_cast ha₁_lt) (by exact_mod_cast hb₂_pos)
    have h1b : (z : ℤ) * b₂ ≤ (z : ℤ) * b₁ * b₂ := by
      have hb1 : (1 : ℤ) ≤ b₁ := by exact_mod_cast hb₁_pos
      have hz0 : (0 : ℤ) ≤ z := by positivity
      have hb20 : (0 : ℤ) ≤ b₂ := by positivity
      have hzb : (z : ℤ) ≤ z * b₁ := le_mul_of_one_le_right hz0 hb1
      exact mul_le_mul_of_nonneg_right hzb hb20
    have h1 : (a₁ : ℤ) * b₂ < (z : ℤ) * b₁ * b₂ := lt_of_lt_of_le h1a h1b
    have h2a : (a₂ : ℤ) * b₁ < (z : ℤ) * b₁ :=
      mul_lt_mul_of_pos_right (by exact_mod_cast ha₂_lt) (by exact_mod_cast hb₁_pos)
    have h2b : (z : ℤ) * b₁ ≤ (z : ℤ) * b₁ * b₂ := by
      have hb2 : (1 : ℤ) ≤ b₂ := by exact_mod_cast hb₂_pos
      have hzb1 : (0 : ℤ) ≤ (z : ℤ) * b₁ := by positivity
      exact le_mul_of_one_le_right hzb1 hb2
    have h2 : (a₂ : ℤ) * b₁ < (z : ℤ) * b₁ * b₂ := lt_of_lt_of_le h2a h2b
    have hz_pos : (0 : ℤ) < (z : ℤ) * b₁ * b₂ := by
      have : (0 : ℤ) < z := by exact_mod_cast hz_pos_nat
      have : (0 : ℤ) < b₁ := by exact_mod_cast hb₁_pos
      have : (0 : ℤ) < b₂ := by exact_mod_cast hb₂_pos
      positivity
    linarith
  have hz2_not_dvd_P : ¬ ((z : ℤ) ^ 2 ∣ P) := by
    intro hdvd
    rcases hdvd with ⟨k, hk⟩
    have hz_pos_nat : 0 < z := lt_trans ha₁_pos ha₁_lt
    have hz2_pos : (0 : ℤ) < (z : ℤ) ^ 2 := by
      have : (0 : ℤ) < z := by exact_mod_cast hz_pos_nat
      positivity
    have ha12_lt : (a₁ : ℤ) * a₂ < (z : ℤ) ^ 2 := by
      have h1 : a₁ * a₂ < z * z := Nat.mul_lt_mul'' ha₁_lt ha₂_lt
      have h1Z : (a₁ : ℤ) * a₂ < (z : ℤ) * z := by exact_mod_cast h1
      linarith [sq (z : ℤ)]
    have hb12_lt : (b₁ : ℤ) * b₂ < (z : ℤ) ^ 2 := by
      have h1 : b₁ * b₂ < z * z := Nat.mul_lt_mul'' hb₁_lt hb₂_lt
      have h1Z : (b₁ : ℤ) * b₂ < (z : ℤ) * z := by exact_mod_cast h1
      linarith [sq (z : ℤ)]
    have ha12_pos : (0 : ℤ) < a₁ * a₂ := by positivity
    have hb12_pos : (0 : ℤ) < b₁ * b₂ := by positivity
    have hP_lt : -(z : ℤ) ^ 2 < P ∧ P < (z : ℤ) ^ 2 := by
      dsimp [P]
      constructor <;> linarith
    have hk0 : k = 0 := by
      rcases lt_trichotomy k 0 with hlt | rfl | hgt
      · have hle : k ≤ -1 := by omega
        have hmul : (z : ℤ) ^ 2 * k ≤ (z : ℤ) ^ 2 * (-1) :=
          mul_le_mul_of_nonneg_left hle (le_of_lt hz2_pos)
        linarith
      · rfl
      · have hge : 1 ≤ k := by omega
        have hmul : (z : ℤ) ^ 2 * 1 ≤ (z : ℤ) ^ 2 * k :=
          mul_le_mul_of_nonneg_left hge (le_of_lt hz2_pos)
        linarith
    rw [hk0, mul_zero] at hk
    exact hP_ne hk
  set lam : ℕ := if z % 2 = 0 then 2 else 1
  have hz_eq : (z : ℤ) = (lam : ℤ) * R * S := by
    have : lam * (R * S) = z := by rw [hRS]; exact hz_odd_mul.2
    have hZ : (lam : ℤ) * ((R : ℤ) * S) = z := by exact_mod_cast this
    linarith
  have hlam2S2_P : ((lam : ℤ) ^ 2 * (S : ℤ) ^ 2) ∣ P := by
    by_cases hev : z % 2 = 0
    · have hlam2 : lam = 2 := by simp [lam, hev]
      rw [hlam2]
      have ⟨ha1_4, hb1_4, ha2_4, hb2_4, hz32⟩ := heven_mod (Nat.dvd_of_mod_eq_zero hev)
      have h4P : (4 : ℤ) ∣ P := by
        set k₁ : ℤ := ((a₁ / 4 : ℕ) : ℤ)
        set l₁ : ℤ := ((b₁ / 4 : ℕ) : ℤ)
        set k₂ : ℤ := ((a₂ / 4 : ℕ) : ℤ)
        set l₂ : ℤ := ((b₂ / 4 : ℕ) : ℤ)
        have ha1 : (a₁ : ℤ) = 4 * k₁ + 1 := by omega
        have hb1 : (b₁ : ℤ) = 4 * l₁ + 1 := by omega
        have ha2 : (a₂ : ℤ) = 4 * k₂ + 1 := by omega
        have hb2 : (b₂ : ℤ) = 4 * l₂ + 1 := by omega
        refine ⟨4 * k₁ * k₂ + k₁ + k₂ - 4 * l₁ * l₂ - l₁ - l₂, ?_⟩
        dsimp [P]; rw [ha1, hb1, ha2, hb2]; ring
      have hcp4S : IsCoprime (4 : ℤ) ((S : ℤ) ^ 2) := by
        have h2S : Nat.Coprime 2 S := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
        have h4S : Nat.Coprime 4 S := (by norm_num : 4 = 2 ^ 2) ▸ h2S.pow_left 2
        exact (h4S.pow_right 2).isCoprime
      simpa using hcp4S.mul_dvd h4P hS2_P
    · have hlam1 : lam = 1 := by simp [lam, hev]
      rw [hlam1]
      simpa using hS2_P
  have hlam2S2_Q : ((lam : ℤ) ^ 2 * (S : ℤ) ^ 2) ∣ Q := by
    by_cases hev : z % 2 = 0
    · have hlam2 : lam = 2 := by simp [lam, hev]
      rw [hlam2]
      have ⟨ha1_4, hb1_4, ha2_4, hb2_4, hz32⟩ := heven_mod (Nat.dvd_of_mod_eq_zero hev)
      have h4Q : (4 : ℤ) ∣ Q := by
        set k₁ : ℤ := ((a₁ / 4 : ℕ) : ℤ)
        set l₁ : ℤ := ((b₁ / 4 : ℕ) : ℤ)
        set k₂ : ℤ := ((a₂ / 4 : ℕ) : ℤ)
        set l₂ : ℤ := ((b₂ / 4 : ℕ) : ℤ)
        set kz : ℤ := ((z / 4 : ℕ) : ℤ)
        have ha1 : (a₁ : ℤ) = 4 * k₁ + 1 := by omega
        have hb1 : (b₁ : ℤ) = 4 * l₁ + 1 := by omega
        have ha2 : (a₂ : ℤ) = 4 * k₂ + 1 := by omega
        have hb2 : (b₂ : ℤ) = 4 * l₂ + 1 := by omega
        have hz4 : (z : ℤ) = 4 * kz + 2 := by omega
        refine ⟨(4 * k₁ * l₂ + k₁ + l₂ + 4 * k₂ * l₁ + k₂ + l₁) -
          (3 * kz * (4 * l₁ + 1) * (4 * l₂ + 1) + 6 * (4 * l₁ * l₂ + l₁ + l₂) + 1), ?_⟩
        dsimp [Q]; rw [ha1, hb1, ha2, hb2, hz4]; ring
      have hcp4S : IsCoprime (4 : ℤ) ((S : ℤ) ^ 2) := by
        have h2S : Nat.Coprime 2 S := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
        have h4S : Nat.Coprime 4 S := (by norm_num : 4 = 2 ^ 2) ▸ h2S.pow_left 2
        exact (h4S.pow_right 2).isCoprime
      simpa using hcp4S.mul_dvd h4Q hS2_Q
    · have hlam1 : lam = 1 := by simp [lam, hev]
      rw [hlam1]
      simpa using hS2_Q
  rcases hlam2S2_P with ⟨U, hU⟩
  rcases hlam2S2_Q with ⟨W, hW⟩
  have hlamS_pos : (0 : ℤ) < (lam : ℤ) ^ 4 * (S : ℤ) ^ 4 := by
    have : 0 < lam := by dsimp [lam]; split_ifs <;> omega
    positivity
  have hnormUW : omegaNorm z U W = (R : ℤ) ^ 4 := by
    have hmul : ((lam : ℤ) ^ 4 * (S : ℤ) ^ 4) * omegaNorm z U W =
        ((lam : ℤ) ^ 4 * (S : ℤ) ^ 4) * (R : ℤ) ^ 4 := by
      calc
        ((lam : ℤ) ^ 4 * (S : ℤ) ^ 4) * omegaNorm z U W
            = omegaNorm z (((lam : ℤ) ^ 2 * (S : ℤ) ^ 2) * U)
                (((lam : ℤ) ^ 2 * (S : ℤ) ^ 2) * W) := by
              unfold omegaNorm; ring
        _ = omegaNorm z P Q := by rw [← hU, ← hW]
        _ = (z : ℤ) ^ 4 := hnormPQ
        _ = ((lam : ℤ) ^ 4 * (S : ℤ) ^ 4) * (R : ℤ) ^ 4 := by rw [hz_eq]; ring
    exact mul_left_cancel₀ (ne_of_gt hlamS_pos) hmul
  have hU_ne : U ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hU; exact hP_ne hU
  have hW_ne : W ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hW; exact hQ_ne hW
  have hR2_not : ¬ ((R : ℤ) ^ 2 ∣ U ∧ (R : ℤ) ^ 2 ∣ W) := by
    rintro ⟨⟨k, hk⟩, _⟩
    apply hz2_not_dvd_P
    refine ⟨k, ?_⟩
    rw [hU, hk, hz_eq]
    ring
  exact ⟨U, W, hnormUW, hU_ne, hW_ne, hR2_not⟩

/-- Elementary Vieta descent for `U^2 - 3 z U W + W^2 = R^4` (`U, W ≠ 0`, `¬ (R^2 ∣ U ∧ R^2 ∣ W)`),
yielding positive integers `X₀, r ≥ 1` with `R^4 = X₀^2 + 3 z r X₀ + r^2`. -/
theorem omegaNorm_vieta_descent {z R : ℕ} {U W : ℤ}
    (hR : 1 ≤ R)
    (hnorm : omegaNorm z U W = (R : ℤ) ^ 4)
    (hU : U ≠ 0) (hW : W ≠ 0)
    (hR2 : ¬ ((R : ℤ) ^ 2 ∣ U ∧ (R : ℤ) ^ 2 ∣ W)) :
    ∃ X₀ r : ℕ, 1 ≤ X₀ ∧ 1 ≤ r ∧ R ^ 4 = X₀ ^ 2 + 3 * z * r * X₀ + r ^ 2 := by
  by_cases hsign : U * W < 0
  · refine ⟨U.natAbs, W.natAbs, Int.natAbs_pos.mpr hU, Int.natAbs_pos.mpr hW, ?_⟩
    have hUW : U * W = -((U.natAbs : ℤ) * (W.natAbs : ℤ)) := by
      have habs : (U.natAbs : ℤ) * (W.natAbs : ℤ) = |U * W| := by
        rw [abs_mul, Int.natCast_natAbs, Int.natCast_natAbs]
      rw [abs_of_neg hsign] at habs
      linarith
    have hU2 : U ^ 2 = (U.natAbs : ℤ) ^ 2 := by rw [← Int.natAbs_sq]
    have hW2 : W ^ 2 = (W.natAbs : ℤ) ^ 2 := by rw [← Int.natAbs_sq]
    unfold omegaNorm at hnorm
    have hZ : (R : ℤ) ^ 4 = (U.natAbs : ℤ) ^ 2 + 3 * z * W.natAbs * U.natAbs + (W.natAbs : ℤ) ^ 2 := by
      linear_combination -hnorm + hU2 + hW2 - 3 * (z : ℤ) * hUW
    exact_mod_cast hZ
  · have hpos : 0 < U * W := lt_of_le_of_ne (not_lt.mp hsign) (Ne.symm (mul_ne_zero hU hW))
    have hUW : U * W = (U.natAbs : ℤ) * (W.natAbs : ℤ) := by
      have habs : (U.natAbs : ℤ) * (W.natAbs : ℤ) = |U * W| := by
        rw [abs_mul, Int.natCast_natAbs, Int.natCast_natAbs]
      rw [abs_of_pos hpos] at habs
      linarith
    have hU2 : U ^ 2 = (U.natAbs : ℤ) ^ 2 := by rw [← Int.natAbs_sq]
    have hW2 : W ^ 2 = (W.natAbs : ℤ) ^ 2 := by rw [← Int.natAbs_sq]
    have hnormNat : omegaNorm z (U.natAbs : ℤ) (W.natAbs : ℤ) = (R : ℤ) ^ 4 := by
      unfold omegaNorm at hnorm ⊢
      linear_combination hnorm - hU2 - hW2 + 3 * (z : ℤ) * hUW
    have hR2Nat : ¬ (R ^ 2 ∣ U.natAbs ∧ R ^ 2 ∣ W.natAbs) := by
      rintro ⟨h1, h2⟩
      apply hR2
      exact ⟨Int.dvd_natAbs.mp (by exact_mod_cast h1), Int.dvd_natAbs.mp (by exact_mod_cast h2)⟩
    suffices descent : ∀ s a b : ℕ, a + b = s → 1 ≤ a → 1 ≤ b →
        omegaNorm z (a : ℤ) (b : ℤ) = (R : ℤ) ^ 4 →
        ¬ (R ^ 2 ∣ a ∧ R ^ 2 ∣ b) →
        ∃ X₀ r : ℕ, 1 ≤ X₀ ∧ 1 ≤ r ∧ R ^ 4 = X₀ ^ 2 + 3 * z * r * X₀ + r ^ 2 from
      descent (U.natAbs + W.natAbs) U.natAbs W.natAbs rfl
        (Int.natAbs_pos.mpr hU) (Int.natAbs_pos.mpr hW) hnormNat hR2Nat
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro a b hab ha hb hnm hndvd
      -- WLOG a ≤ b by symmetry of omegaNorm
      suffices wlog_le : ∀ x y : ℕ, x + y = s → 1 ≤ x → x ≤ y →
          omegaNorm z (x : ℤ) (y : ℤ) = (R : ℤ) ^ 4 →
          ¬ (R ^ 2 ∣ x ∧ R ^ 2 ∣ y) →
          ∃ X₀ r : ℕ, 1 ≤ X₀ ∧ 1 ≤ r ∧ R ^ 4 = X₀ ^ 2 + 3 * z * r * X₀ + r ^ 2 by
        rcases le_total a b with hle | hle
        · exact wlog_le a b hab ha hle hnm hndvd
        · refine wlog_le b a (by omega) hb hle ?_ (fun ⟨h1, h2⟩ => hndvd ⟨h2, h1⟩)
          unfold omegaNorm at hnm ⊢
          linarith
      intro x y hxy hx hle hnm' hndvd'
      by_cases hgt : 3 * z * x < y
      · refine ⟨x, y - 3 * z * x, hx, by omega, ?_⟩
        set r := y - 3 * z * x
        have hy_eq : (y : ℤ) = 3 * z * x + r := by
          dsimp [r]
          zify [le_of_lt hgt]
          ring
        unfold omegaNorm at hnm'
        have hZ : (R : ℤ) ^ 4 = (x : ℤ) ^ 2 + 3 * z * r * x + r ^ 2 := by
          rw [hy_eq] at hnm'
          linarith
        exact_mod_cast hZ
      · by_cases heq : y = 3 * z * x
        · exfalso
          unfold omegaNorm at hnm'
          have hyZ : (y : ℤ) = 3 * z * x := by exact_mod_cast heq
          rw [hyZ] at hnm'
          have hxsq : (x : ℤ) ^ 2 = ((R : ℤ) ^ 2) ^ 2 := by linarith
          have hx_eq : x = R ^ 2 := by
            have hfac : ((x : ℤ) - ((R ^ 2 : ℕ) : ℤ)) * ((x : ℤ) + ((R ^ 2 : ℕ) : ℤ)) = 0 := by
              push_cast
              linear_combination hxsq
            rcases mul_eq_zero.mp hfac with h0 | h0 <;> omega
          apply hndvd'
          refine ⟨⟨1, by omega⟩, ⟨3 * z, ?_⟩⟩
          rw [heq, hx_eq]
          ring
        · have hlt : y < 3 * z * x := by omega
          set y' := 3 * z * x - y
          have hy'pos : 1 ≤ y' := by omega
          -- From y^2 - 3 z x y + x^2 = R^4 ≥ 1 and x ≤ y, we get y + x > 3 z x, so y' < x ≤ y
          have hy'lt : y' < x := by
            unfold omegaNorm at hnm'
            have hR4 : (1 : ℤ) ≤ (R : ℤ) ^ 4 := one_le_pow₀ (by exact_mod_cast hR)
            have hleZ : (x : ℤ) ≤ y := by exact_mod_cast hle
            have hx2le : (x : ℤ) ^ 2 ≤ (x : ℤ) * y := by
              rw [sq]
              exact mul_le_mul_of_nonneg_left hleZ (by positivity)
            have hprod : 1 ≤ (y : ℤ) * ((y : ℤ) + x - 3 * z * x) := by linarith
            have hgt0 : 0 < (y : ℤ) + x - 3 * z * x := by
              by_contra hle0
              push Not at hle0
              have hnp : (y : ℤ) * ((y : ℤ) + x - 3 * z * x) ≤ 0 :=
                mul_nonpos_of_nonneg_of_nonpos (by positivity) hle0
              linarith
            have hy'Z : (y' : ℤ) = 3 * z * x - y := by
              dsimp [y']; zify [le_of_lt hlt]
            omega
          have hnm_next : omegaNorm z (x : ℤ) (y' : ℤ) = (R : ℤ) ^ 4 := by
            unfold omegaNorm at hnm' ⊢
            have hy'Z : (y' : ℤ) = 3 * z * x - y := by
              dsimp [y']; zify [le_of_lt hlt]
            rw [hy'Z]
            linarith
          have hndvd_next : ¬ (R ^ 2 ∣ x ∧ R ^ 2 ∣ y') := by
            rintro ⟨h1, h2⟩
            apply hndvd'
            refine ⟨h1, ?_⟩
            have hadd : y' + y = 3 * z * x := by omega
            have h3 : R ^ 2 ∣ y' + y := by
              rw [hadd]
              exact dvd_mul_of_dvd_right h1 (3 * z)
            exact (Nat.dvd_add_right h2).mp h3
          exact ih (x + y') (by omega) x y' rfl hx hy'pos hnm_next hndvd_next

/-- Both unitary factors `R` and `S` of a Markov collision satisfy the positive-parameter
quadratic equation `F^4 = X₀^2 + 3 z r X₀ + r^2` (`X₀, r ≥ 1`). -/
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
  rcases markov_collision_unitary_split h₁ h₂ hne with
    ⟨hz5, u₁, u₂, hu₁, hu₂, hune, hRS, hcopRS, hR1, hS1⟩
  refine ⟨hz5, u₁, u₂, hu₁, hu₂, hune, hRS, hcopRS, hR1, hS1, ?_⟩
  set zt := oddPart2 z
  set R := Nat.gcd zt (Int.natAbs ((u₁ : ℤ) - u₂))
  set S := Nat.gcd zt (u₁ + u₂)
  rcases exists_markov_ordered_charRoot hu₁ with ⟨a₁, b₁, hab₁, ha₁_mod⟩
  rcases exists_markov_ordered_charRoot hu₂ with ⟨a₂, b₂, hab₂, ha₂_mod⟩
  have ⟨hx₁1, hlt₁, hy₁z⟩ := markov_strict_of_ge_five h₁ hz5
  have ⟨hx₂1, hlt₂, hy₂z⟩ := markov_strict_of_ge_five h₂ hz5
  have ⟨hcp_xy₁, hcp_xz₁, hcp_yz₁⟩ := markov_pairwise_coprime h₁
  have ⟨hcp_xy₂, hcp_xz₂, hcp_yz₂⟩ := markov_pairwise_coprime h₂
  have hz_odd_mul := oddPart2_odd_and_mul ⟨x₁, y₁, h₁⟩
  have h1sqZ : (z : ℤ) ∣ (u₁ : ℤ) ^ 2 + 1 := by
    exact_mod_cast Nat.modEq_zero_iff_dvd.mp hu₁.2.2.1
  have h2sqZ : (z : ℤ) ∣ (u₂ : ℤ) ^ 2 + 1 := by
    exact_mod_cast Nat.modEq_zero_iff_dvd.mp hu₂.2.2.1
  have hprops₁ : 0 < a₁ ∧ 0 < b₁ ∧ a₁ < z ∧ b₁ < z ∧
      a₁ ^ 2 + b₁ ^ 2 + z ^ 2 = 3 * a₁ * b₁ * z ∧
      Nat.Coprime a₁ b₁ ∧ Nat.Coprime b₁ z ∧
      (2 ∣ z → a₁ % 4 = 1 ∧ b₁ % 4 = 1) := by
    rcases hab₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by omega, by omega, by omega, hy₁z, h₁.2.2.2, hcp_xy₁, hcp_yz₁,
        fun h2 => markov_even_xy_mod_four h₁ h2⟩
    · exact ⟨by omega, by omega, hy₁z, by omega, by linarith [h₁.2.2.2], hcp_xy₁.symm, hcp_xz₁,
        fun h2 => (markov_even_xy_mod_four h₁ h2).symm⟩
  have hprops₂ : 0 < a₂ ∧ 0 < b₂ ∧ a₂ < z ∧ b₂ < z ∧
      a₂ ^ 2 + b₂ ^ 2 + z ^ 2 = 3 * a₂ * b₂ * z ∧
      Nat.Coprime a₂ b₂ ∧ Nat.Coprime b₂ z ∧ Nat.Coprime a₂ z ∧
      (2 ∣ z → a₂ % 4 = 1 ∧ b₂ % 4 = 1) := by
    rcases hab₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨by omega, by omega, by omega, hy₂z, h₂.2.2.2, hcp_xy₂, hcp_yz₂, hcp_xz₂,
        fun h2 => markov_even_xy_mod_four h₂ h2⟩
    · exact ⟨by omega, by omega, hy₂z, by omega, by linarith [h₂.2.2.2], hcp_xy₂.symm, hcp_xz₂,
        hcp_yz₂, fun h2 => (markov_even_xy_mod_four h₂ h2).symm⟩
  have hneq_ab : (a₁ ≠ b₂ ∨ b₁ ≠ a₂) ∧ (a₁ ≠ a₂ ∨ b₁ ≠ b₂) := by
    constructor
    · by_contra hall
      push Not at hall
      rcases hab₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hab₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · omega
      · exact hne (Prod.ext hall.1 hall.2)
      · exact hne (Prod.ext hall.2 hall.1)
      · omega
    · by_contra hall
      push Not at hall
      rcases hab₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hab₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne (Prod.ext hall.1 hall.2)
      · omega
      · omega
      · exact hne (Prod.ext hall.2 hall.1)
  constructor
  · -- Bound R^4 using (a₁, b₁), (a₂, b₂), v₁ = u₁, v₂ = u₂, S ∣ u₁ + u₂
    have hS_sum : (S : ℤ) ∣ (u₁ : ℤ) + u₂ := by
      exact_mod_cast Nat.gcd_dvd_right zt (u₁ + u₂)
    rcases collision_reduced_norm hprops₁.1 hprops₁.2.1 hprops₂.1 hprops₂.2.1
        hprops₁.2.2.1 hprops₁.2.2.2.1 hprops₂.2.2.1 hprops₂.2.2.2.1
        hprops₁.2.2.2.2.1 hprops₂.2.2.2.2.1 hprops₁.2.2.2.2.2.1 hprops₂.2.2.2.2.2.1
        hprops₁.2.2.2.2.2.2.1 hprops₂.2.2.2.2.2.2.1 hneq_ab.1 hz_odd_mul
        (fun h2 => ⟨(hprops₁.2.2.2.2.2.2.2 h2).1, (hprops₁.2.2.2.2.2.2.2 h2).2,
                    (hprops₂.2.2.2.2.2.2.2.2 h2).1, (hprops₂.2.2.2.2.2.2.2.2 h2).2,
                    markov_even_mod_32 h₁ h2⟩)
        hRS hS1 h1sqZ ha₁_mod ha₂_mod hS_sum with
      ⟨U, W, hnorm, hU, hW, hR2⟩
    exact omegaNorm_vieta_descent (by omega) hnorm hU hW hR2
  · -- Bound S^4 by swapping (a₂, b₂) -> (b₂, a₂) with v₂ = -u₂ and R ∣ u₁ - u₂
    have hb₂_mod : (b₂ : ℤ) ≡ (-(u₂ : ℤ)) * a₂ [ZMOD z] := by
      have hmul : (-(u₂ : ℤ)) * a₂ ≡ (-(u₂ : ℤ)) * (u₂ : ℤ) * b₂ [ZMOD z] := by
        simpa [mul_assoc] using ha₂_mod.mul_left (-(u₂ : ℤ))
      have hu2sq : (-(u₂ : ℤ)) * (u₂ : ℤ) ≡ 1 [ZMOD z] := by
        rw [Int.modEq_iff_dvd]
        rcases h2sqZ with ⟨k, hk⟩
        exact ⟨k, by linarith⟩
      have hstep := hmul.trans (hu2sq.mul_right (b₂ : ℤ))
      simpa using hstep.symm
    have hR_sum : (R : ℤ) ∣ (u₁ : ℤ) + -(u₂ : ℤ) := by
      have hdvd : R ∣ Int.natAbs ((u₁ : ℤ) - u₂) := Nat.gcd_dvd_right zt _
      have hZ : (R : ℤ) ∣ (u₁ : ℤ) - u₂ := Int.dvd_natAbs.mp (by exact_mod_cast hdvd)
      simpa [sub_eq_add_neg] using hZ
    rcases collision_reduced_norm hprops₁.1 hprops₁.2.1 hprops₂.2.1 hprops₂.1
        hprops₁.2.2.1 hprops₁.2.2.2.1 hprops₂.2.2.2.1 hprops₂.2.2.1
        hprops₁.2.2.2.2.1 (by linarith [hprops₂.2.2.2.2.1])
        hprops₁.2.2.2.2.2.1 hprops₂.2.2.2.2.2.1.symm
        hprops₁.2.2.2.2.2.2.1 hprops₂.2.2.2.2.2.2.2.1 hneq_ab.2 hz_odd_mul
        (fun h2 => ⟨(hprops₁.2.2.2.2.2.2.2 h2).1, (hprops₁.2.2.2.2.2.2.2 h2).2,
                    (hprops₂.2.2.2.2.2.2.2.2 h2).2, (hprops₂.2.2.2.2.2.2.2.2 h2).1,
                    markov_even_mod_32 h₁ h2⟩)
        (by rw [mul_comm]; exact hRS) hR1 h1sqZ ha₁_mod hb₂_mod hR_sum with
      ⟨U, W, hnorm, hU, hW, hS2⟩
    exact omegaNorm_vieta_descent (by omega) hnorm hU hW hS2

/-! ## 3. Mod-48 / Mod-96 Sharpening & Unconditional Theorem 1 -/

/-- Any integer coprime to `6` satisfies `R^4 ≡ 1 [MOD 48]`. -/
theorem pow_four_mod_48_of_coprime_six {R : ℕ} (h2 : ¬ (2 ∣ R)) (h3 : ¬ (3 ∣ R)) :
    R ^ 4 % 48 = 1 := by
  have hmod : R % 12 = 1 ∨ R % 12 = 5 ∨ R % 12 = 7 ∨ R % 12 = 11 := by omega
  have hpow : R ^ 4 % 48 = (R % 48) ^ 4 % 48 := Nat.pow_mod R 4 48
  have hrem : R % 48 = 1 ∨ R % 48 = 5 ∨ R % 48 = 7 ∨ R % 48 = 11 ∨
      R % 48 = 13 ∨ R % 48 = 17 ∨ R % 48 = 19 ∨ R % 48 = 23 ∨
      R % 48 = 25 ∨ R % 48 = 29 ∨ R % 48 = 31 ∨ R % 48 = 35 ∨
      R % 48 = 37 ∨ R % 48 = 41 ∨ R % 48 = 43 ∨ R % 48 = 47 := by omega
  rw [hpow]
  rcases hrem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    rw [h] <;> decide

/-- Admissible residues mod `48` for odd Markov numbers (`z % 4 = 1`, `3 ∤ z`). -/
theorem markov_odd_mod_48_admissible {z : ℕ} (h : IsMarkovNumber z) (hodd : z % 2 = 1) :
    z % 48 = 1 ∨ z % 48 = 5 ∨ z % 48 = 13 ∨ z % 48 = 17 ∨
    z % 48 = 25 ∨ z % 48 = 29 ∨ z % 48 = 37 ∨ z % 48 = 41 := by
  have h4 := markov_number_mod_four h
  have h3 := markov_number_not_dvd_three h
  omega

/-- Admissible residues mod `96` for even Markov numbers (`z % 32 = 2`, `3 ∤ z`). -/
theorem markov_even_mod_96_admissible {z : ℕ} (h : IsMarkovNumber z) (hev : z % 2 = 0) :
    z % 96 = 2 ∨ z % 96 = 34 := by
  have h32 := markov_number_even_mod_32 h (Nat.dvd_of_mod_eq_zero hev)
  have h3 := markov_number_not_dvd_three h
  omega

/-- Finite mod-48 certificate check over `{1, ..., 29}^2`: every `(X₀, r)` with
`X₀^2 + 3 * zr * r * X₀ + r^2 ≡ 1 (mod 48)` satisfies `3 r X₀ ≥ A` and
`3 r X₀ + X₀^2 + r^2 ≥ A + B`. -/
def checkMod48Range (zr A B : ℕ) : Bool :=
  (List.range 29).all fun i =>
    let x := i + 1
    (List.range 29).all fun j =>
      let r := j + 1
      if (x * x + 3 * zr * r * x + r * r) % 48 == 1 then
        decide (A ≤ 3 * r * x ∧ A + B ≤ 3 * r * x + x * x + r * r)
      else true

theorem mod48_quad_lower_bound {z X₀ r A B : ℕ} (hz : 1 ≤ z) (hX : 1 ≤ X₀) (hr : 1 ≤ r)
    (hA : A ≤ 90) (hB : B ≤ 901)
    (hcert : checkMod48Range (z % 48) A B = true)
    (hmod : (X₀ ^ 2 + 3 * z * r * X₀ + r ^ 2) % 48 = 1) :
    A * z + B ≤ X₀ ^ 2 + 3 * z * r * X₀ + r ^ 2 := by
  by_cases hbig : 30 ≤ X₀ ∨ 30 ≤ r
  · have hprod : 30 ≤ r * X₀ := by
      rcases hbig with h1 | h2 <;> nlinarith
    have hsq : 901 ≤ X₀ ^ 2 + r ^ 2 := by
      rcases hbig with h1 | h2 <;> nlinarith
    nlinarith
  · push Not at hbig
    have hmemX : X₀ - 1 ∈ List.range 29 := List.mem_range.mpr (by omega)
    have hmemr : r - 1 ∈ List.range 29 := List.mem_range.mpr (by omega)
    unfold checkMod48Range at hcert
    have h1 := (List.all_eq_true.mp hcert) (X₀ - 1) hmemX
    have h2 := (List.all_eq_true.mp h1) (r - 1) hmemr
    have hXeq : X₀ - 1 + 1 = X₀ := by omega
    have hreq : r - 1 + 1 = r := by omega
    rw [hXeq, hreq] at h2
    have hmod_res : (X₀ * X₀ + 3 * (z % 48) * r * X₀ + r * r) % 48 = 1 := by
      have hzsplit : z = 48 * (z / 48) + z % 48 := (Nat.div_add_mod z 48).symm
      have heq : X₀ ^ 2 + 3 * z * r * X₀ + r ^ 2 =
          (X₀ * X₀ + 3 * (z % 48) * r * X₀ + r * r) + 48 * (3 * (z / 48) * r * X₀) := by
        conv_lhs => rw [hzsplit]
        ring
      rw [heq, Nat.add_mul_mod_self_left] at hmod
      exact hmod
    simp only [hmod_res, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at h2
    rcases h2 with ⟨hslope, hsum⟩
    have hsq1 : X₀ ^ 2 = X₀ * X₀ := sq X₀
    have hsq2 : r ^ 2 = r * r := sq r
    rw [hsq1, hsq2]
    have hmul_comm : 3 * z * r * X₀ = (3 * r * X₀) * z := by ring
    rw [hmul_comm]
    have hz1 : 1 ≤ z := hz
    nlinarith

private theorem cert_odd_1 : checkMod48Range 1 72 73 = true := by decide
private theorem cert_odd_5 : checkMod48Range 5 72 73 = true := by decide
private theorem cert_odd_17 : checkMod48Range 17 72 73 = true := by decide
private theorem cert_odd_37 : checkMod48Range 37 72 73 = true := by decide
private theorem cert_odd_25 : checkMod48Range 25 63 58 = true := by decide
private theorem cert_odd_41 : checkMod48Range 41 63 58 = true := by decide
private theorem cert_odd_13 : checkMod48Range 13 27 82 = true := by decide
private theorem cert_odd_29 : checkMod48Range 29 27 82 = true := by decide
private theorem cert_even_2 : checkMod48Range 2 18 13 = true := by decide
private theorem cert_even_34 : checkMod48Range 34 18 13 = true := by decide

private theorem factor_pow_four_mod_48 {z F : ℕ} (hmk : IsMarkovNumber z)
    (hFdvd : F ∣ oddPart2 z) : F ^ 4 % 48 = 1 := by
  have ⟨hzt_odd, hzt_mul⟩ := oddPart2_odd_and_mul hmk
  have hzt_dvd_z : oddPart2 z ∣ z := ⟨if z % 2 = 0 then 2 else 1, by linarith⟩
  have hF_dvd_z : F ∣ z := dvd_trans hFdvd hzt_dvd_z
  have h2 : ¬ (2 ∣ F) := by
    intro h2F
    have : 2 ∣ oddPart2 z := dvd_trans h2F hFdvd
    omega
  have h3 : ¬ (3 ∣ F) := fun h3F => markov_number_not_dvd_three hmk (dvd_trans h3F hF_dvd_z)
  exact pow_four_mod_48_of_coprime_six h2 h3

/-- **Theorem 1 (Odd Residue Refinement `72 z + 73`):** For any odd colliding Markov number
`z ≡ 1, 5, 17, 37 (mod 48)`, both unitary factors `R, S` satisfy `min(R, S)^4 ≥ 72 z + 73`. -/
theorem theorem1_odd_residue_72_73 {x₁ y₁ x₂ y₂ z : ℕ}
    (h₁ : IsMarkovTriple x₁ y₁ z) (h₂ : IsMarkovTriple x₂ y₂ z)
    (hne : (x₁, y₁) ≠ (x₂, y₂))
    (hres : z % 48 = 1 ∨ z % 48 = 5 ∨ z % 48 = 17 ∨ z % 48 = 37) :
    ∃ R S : ℕ, R * S = z ∧ Nat.Coprime R S ∧ 1 < R ∧ 1 < S ∧
      72 * z + 73 ≤ (min R S) ^ 4 := by
  rcases markov_collision_vieta_quadratic h₁ h₂ hne with
    ⟨hz5, u₁, u₂, _, _, _, hRS, hcopRS, hR1, hS1, ⟨X₁, r₁, hX₁, hr₁, hR4⟩, ⟨X₂, r₂, hX₂, hr₂, hS4⟩⟩
  set R := Nat.gcd (oddPart2 z) (Int.natAbs ((u₁ : ℤ) - u₂))
  set S := Nat.gcd (oddPart2 z) (u₁ + u₂)
  have hodd : z % 2 = 1 := by omega
  have hzt : oddPart2 z = z := by unfold oddPart2; simp [hodd]
  have hcert : checkMod48Range (z % 48) 72 73 = true := by
    rcases hres with h | h | h | h <;> rw [h]
    · exact cert_odd_1
    · exact cert_odd_5
    · exact cert_odd_17
    · exact cert_odd_37
  have hRmod : (X₁ ^ 2 + 3 * z * r₁ * X₁ + r₁ ^ 2) % 48 = 1 := by
    rw [← hR4]
    exact factor_pow_four_mod_48 ⟨x₁, y₁, h₁⟩ ⟨S, hRS.symm⟩
  have hSmod : (X₂ ^ 2 + 3 * z * r₂ * X₂ + r₂ ^ 2) % 48 = 1 := by
    rw [← hS4]
    exact factor_pow_four_mod_48 ⟨x₁, y₁, h₁⟩ ⟨R, by rw [mul_comm]; exact hRS.symm⟩
  have hRbd : 72 * z + 73 ≤ R ^ 4 := by
    rw [hR4]
    exact mod48_quad_lower_bound (by omega) hX₁ hr₁ (by omega) (by omega) hcert hRmod
  have hSbd : 72 * z + 73 ≤ S ^ 4 := by
    rw [hS4]
    exact mod48_quad_lower_bound (by omega) hX₂ hr₂ (by omega) (by omega) hcert hSmod
  refine ⟨R, S, hzt ▸ hRS, hcopRS, hR1, hS1, ?_⟩
  rcases le_total R S with hle | hle
  · rwa [min_eq_left hle]
  · rwa [min_eq_right hle]

/-- **Theorem 1 (Odd Residue Refinement `63 z + 58`):** For any odd colliding Markov number
`z ≡ 25, 41 (mod 48)`, both unitary factors `R, S` satisfy `min(R, S)^4 ≥ 63 z + 58`. -/
theorem theorem1_odd_residue_63_58 {x₁ y₁ x₂ y₂ z : ℕ}
    (h₁ : IsMarkovTriple x₁ y₁ z) (h₂ : IsMarkovTriple x₂ y₂ z)
    (hne : (x₁, y₁) ≠ (x₂, y₂))
    (hres : z % 48 = 25 ∨ z % 48 = 41) :
    ∃ R S : ℕ, R * S = z ∧ Nat.Coprime R S ∧ 1 < R ∧ 1 < S ∧
      63 * z + 58 ≤ (min R S) ^ 4 := by
  rcases markov_collision_vieta_quadratic h₁ h₂ hne with
    ⟨hz5, u₁, u₂, _, _, _, hRS, hcopRS, hR1, hS1, ⟨X₁, r₁, hX₁, hr₁, hR4⟩, ⟨X₂, r₂, hX₂, hr₂, hS4⟩⟩
  set R := Nat.gcd (oddPart2 z) (Int.natAbs ((u₁ : ℤ) - u₂))
  set S := Nat.gcd (oddPart2 z) (u₁ + u₂)
  have hodd : z % 2 = 1 := by omega
  have hzt : oddPart2 z = z := by unfold oddPart2; simp [hodd]
  have hcert : checkMod48Range (z % 48) 63 58 = true := by
    rcases hres with h | h <;> rw [h]
    · exact cert_odd_25
    · exact cert_odd_41
  have hRmod : (X₁ ^ 2 + 3 * z * r₁ * X₁ + r₁ ^ 2) % 48 = 1 := by
    rw [← hR4]
    exact factor_pow_four_mod_48 ⟨x₁, y₁, h₁⟩ ⟨S, hRS.symm⟩
  have hSmod : (X₂ ^ 2 + 3 * z * r₂ * X₂ + r₂ ^ 2) % 48 = 1 := by
    rw [← hS4]
    exact factor_pow_four_mod_48 ⟨x₁, y₁, h₁⟩ ⟨R, by rw [mul_comm]; exact hRS.symm⟩
  have hRbd : 63 * z + 58 ≤ R ^ 4 := by
    rw [hR4]
    exact mod48_quad_lower_bound (by omega) hX₁ hr₁ (by omega) (by omega) hcert hRmod
  have hSbd : 63 * z + 58 ≤ S ^ 4 := by
    rw [hS4]
    exact mod48_quad_lower_bound (by omega) hX₂ hr₂ (by omega) (by omega) hcert hSmod
  refine ⟨R, S, hzt ▸ hRS, hcopRS, hR1, hS1, ?_⟩
  rcases le_total R S with hle | hle
  · rwa [min_eq_left hle]
  · rwa [min_eq_right hle]

/-- **Theorem 1 (Unconditional Odd Unitary Bound):** Every odd Markov collision at `z`
admits a nontrivial coprime unitary split `z = R * S` with `min(R, S)^4 ≥ 27 z + 82`. -/
theorem theorem1_odd_unitary_bound {x₁ y₁ x₂ y₂ z : ℕ}
    (h₁ : IsMarkovTriple x₁ y₁ z) (h₂ : IsMarkovTriple x₂ y₂ z)
    (hne : (x₁, y₁) ≠ (x₂, y₂)) (hodd : z % 2 = 1) :
    ∃ R S : ℕ, R * S = z ∧ Nat.Coprime R S ∧ 1 < R ∧ 1 < S ∧
      27 * z + 82 ≤ (min R S) ^ 4 := by
  have hadm := markov_odd_mod_48_admissible ⟨x₁, y₁, h₁⟩ hodd
  have hzpos := (markov_pos h₁).2.2
  rcases hadm with h | h | h | h | h | h | h | h
  · rcases theorem1_odd_residue_72_73 h₁ h₂ hne (Or.inl h) with ⟨R, S, h1, h2, h3, h4, hbd⟩
    exact ⟨R, S, h1, h2, h3, h4, by omega⟩
  · rcases theorem1_odd_residue_72_73 h₁ h₂ hne (Or.inr (Or.inl h)) with ⟨R, S, h1, h2, h3, h4, hbd⟩
    exact ⟨R, S, h1, h2, h3, h4, by omega⟩
  · rcases markov_collision_vieta_quadratic h₁ h₂ hne with
      ⟨hz5, u₁, u₂, _, _, _, hRS, hcopRS, hR1, hS1, ⟨X₁, r₁, hX₁, hr₁, hR4⟩, ⟨X₂, r₂, hX₂, hr₂, hS4⟩⟩
    set R := Nat.gcd (oddPart2 z) (Int.natAbs ((u₁ : ℤ) - u₂))
    set S := Nat.gcd (oddPart2 z) (u₁ + u₂)
    have hzt : oddPart2 z = z := by unfold oddPart2; simp [hodd]
    have hRmod : (X₁ ^ 2 + 3 * z * r₁ * X₁ + r₁ ^ 2) % 48 = 1 := by
      rw [← hR4]; exact factor_pow_four_mod_48 ⟨x₁, y₁, h₁⟩ ⟨S, hRS.symm⟩
    have hSmod : (X₂ ^ 2 + 3 * z * r₂ * X₂ + r₂ ^ 2) % 48 = 1 := by
      rw [← hS4]; exact factor_pow_four_mod_48 ⟨x₁, y₁, h₁⟩ ⟨R, by rw [mul_comm]; exact hRS.symm⟩
    have hRbd : 27 * z + 82 ≤ R ^ 4 := by
      rw [hR4]; exact mod48_quad_lower_bound (by omega) hX₁ hr₁ (by omega) (by omega) (h ▸ cert_odd_13) hRmod
    have hSbd : 27 * z + 82 ≤ S ^ 4 := by
      rw [hS4]; exact mod48_quad_lower_bound (by omega) hX₂ hr₂ (by omega) (by omega) (h ▸ cert_odd_13) hSmod
    refine ⟨R, S, hzt ▸ hRS, hcopRS, hR1, hS1, ?_⟩
    rcases le_total R S with hle | hle
    · rwa [min_eq_left hle]
    · rwa [min_eq_right hle]
  · rcases theorem1_odd_residue_72_73 h₁ h₂ hne (Or.inr (Or.inr (Or.inl h))) with ⟨R, S, h1, h2, h3, h4, hbd⟩
    exact ⟨R, S, h1, h2, h3, h4, by omega⟩
  · rcases theorem1_odd_residue_63_58 h₁ h₂ hne (Or.inl h) with ⟨R, S, h1, h2, h3, h4, hbd⟩
    exact ⟨R, S, h1, h2, h3, h4, by omega⟩
  · rcases markov_collision_vieta_quadratic h₁ h₂ hne with
      ⟨hz5, u₁, u₂, _, _, _, hRS, hcopRS, hR1, hS1, ⟨X₁, r₁, hX₁, hr₁, hR4⟩, ⟨X₂, r₂, hX₂, hr₂, hS4⟩⟩
    set R := Nat.gcd (oddPart2 z) (Int.natAbs ((u₁ : ℤ) - u₂))
    set S := Nat.gcd (oddPart2 z) (u₁ + u₂)
    have hzt : oddPart2 z = z := by unfold oddPart2; simp [hodd]
    have hRmod : (X₁ ^ 2 + 3 * z * r₁ * X₁ + r₁ ^ 2) % 48 = 1 := by
      rw [← hR4]; exact factor_pow_four_mod_48 ⟨x₁, y₁, h₁⟩ ⟨S, hRS.symm⟩
    have hSmod : (X₂ ^ 2 + 3 * z * r₂ * X₂ + r₂ ^ 2) % 48 = 1 := by
      rw [← hS4]; exact factor_pow_four_mod_48 ⟨x₁, y₁, h₁⟩ ⟨R, by rw [mul_comm]; exact hRS.symm⟩
    have hRbd : 27 * z + 82 ≤ R ^ 4 := by
      rw [hR4]; exact mod48_quad_lower_bound (by omega) hX₁ hr₁ (by omega) (by omega) (h ▸ cert_odd_29) hRmod
    have hSbd : 27 * z + 82 ≤ S ^ 4 := by
      rw [hS4]; exact mod48_quad_lower_bound (by omega) hX₂ hr₂ (by omega) (by omega) (h ▸ cert_odd_29) hSmod
    refine ⟨R, S, hzt ▸ hRS, hcopRS, hR1, hS1, ?_⟩
    rcases le_total R S with hle | hle
    · rwa [min_eq_left hle]
    · rwa [min_eq_right hle]
  · rcases theorem1_odd_residue_72_73 h₁ h₂ hne (Or.inr (Or.inr (Or.inr h))) with ⟨R, S, h1, h2, h3, h4, hbd⟩
    exact ⟨R, S, h1, h2, h3, h4, by omega⟩
  · rcases theorem1_odd_residue_63_58 h₁ h₂ hne (Or.inr h) with ⟨R, S, h1, h2, h3, h4, hbd⟩
    exact ⟨R, S, h1, h2, h3, h4, by omega⟩

/-- **Theorem 1 (Unconditional Even Unitary Bound):** Every even Markov collision at `z`
satisfies `z ≡ 2 (mod 32)`, `z % 96 ∈ {2, 34}`, and admits a nontrivial coprime unitary
split `z = 2 * R * S` with `min(R, S)^4 ≥ 18 z + 13`. -/
theorem theorem1_even_unitary_bound {x₁ y₁ x₂ y₂ z : ℕ}
    (h₁ : IsMarkovTriple x₁ y₁ z) (h₂ : IsMarkovTriple x₂ y₂ z)
    (hne : (x₁, y₁) ≠ (x₂, y₂)) (hev : z % 2 = 0) :
    z % 32 = 2 ∧ (z % 96 = 2 ∨ z % 96 = 34) ∧
    ∃ R S : ℕ, 2 * (R * S) = z ∧ Nat.Coprime R S ∧ 1 < R ∧ 1 < S ∧
      18 * z + 13 ≤ (min R S) ^ 4 := by
  have h32 := markov_even_mod_32 h₁ (Nat.dvd_of_mod_eq_zero hev)
  have h96 := markov_even_mod_96_admissible ⟨x₁, y₁, h₁⟩ hev
  rcases markov_collision_vieta_quadratic h₁ h₂ hne with
    ⟨hz5, u₁, u₂, _, _, _, hRS, hcopRS, hR1, hS1, ⟨X₁, r₁, hX₁, hr₁, hR4⟩, ⟨X₂, r₂, hX₂, hr₂, hS4⟩⟩
  set R := Nat.gcd (oddPart2 z) (Int.natAbs ((u₁ : ℤ) - u₂))
  set S := Nat.gcd (oddPart2 z) (u₁ + u₂)
  have h2RS : 2 * (R * S) = z := by
    have := (oddPart2_odd_and_mul ⟨x₁, y₁, h₁⟩).2
    simp only [hev, ↓reduceIte] at this
    rw [hRS]
    exact this
  have hcert : checkMod48Range (z % 48) 18 13 = true := by
    have h48 : z % 48 = 2 ∨ z % 48 = 34 := by omega
    rcases h48 with h | h <;> rw [h]
    · exact cert_even_2
    · exact cert_even_34
  have hRmod : (X₁ ^ 2 + 3 * z * r₁ * X₁ + r₁ ^ 2) % 48 = 1 := by
    rw [← hR4]; exact factor_pow_four_mod_48 ⟨x₁, y₁, h₁⟩ ⟨S, hRS.symm⟩
  have hSmod : (X₂ ^ 2 + 3 * z * r₂ * X₂ + r₂ ^ 2) % 48 = 1 := by
    rw [← hS4]; exact factor_pow_four_mod_48 ⟨x₁, y₁, h₁⟩ ⟨R, by rw [mul_comm]; exact hRS.symm⟩
  have hRbd : 18 * z + 13 ≤ R ^ 4 := by
    rw [hR4]; exact mod48_quad_lower_bound (by omega) hX₁ hr₁ (by omega) (by omega) hcert hRmod
  have hSbd : 18 * z + 13 ≤ S ^ 4 := by
    rw [hS4]; exact mod48_quad_lower_bound (by omega) hX₂ hr₂ (by omega) (by omega) hcert hSmod
  refine ⟨h32, h96, R, S, h2RS, hcopRS, hR1, hS1, ?_⟩
  rcases le_total R S with hle | hle
  · rwa [min_eq_left hle]
  · rwa [min_eq_right hle]

/-- **Theorem 1 (Unified Mod-48 / Mod-96 Unitary Collision Bounds):** Any two distinct
normalized Markov triples `(x₁, y₁, z) ≠ (x₂, y₂, z)` force `5 ≤ z` and distinct
characteristic roots `u₁ ≠ u₂` whose coprime unitary factors
`R = gcd(oddPart2 z, |u₁ - u₂|)` and `S = gcd(oddPart2 z, u₁ + u₂)` satisfy
`R * S = oddPart2 z`, `Nat.Coprime R S`, `1 < R`, `1 < S`, and:
- Odd `z`: `min(R, S)^4 ≥ 27 z + 82` (sharpening to `72 z + 73` for
  `z % 48 ∈ {1, 5, 17, 37}` and `63 z + 58` for `z % 48 ∈ {25, 41}`);
- Even `z`: `z % 32 = 2`, `z % 96 ∈ {2, 34}`, `2 * (R * S) = z`, and
  `min(R, S)^4 ≥ 18 z + 13`. -/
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
  rcases markov_collision_vieta_quadratic h₁ h₂ hne with
    ⟨hz5, u₁, u₂, hu₁, hu₂, hune, hRS, hcopRS, hR1, hS1,
     ⟨X₁, r₁, hX₁, hr₁, hR4⟩, ⟨X₂, r₂, hX₂, hr₂, hS4⟩⟩
  set zt := oddPart2 z
  set R := Nat.gcd zt (Int.natAbs ((u₁ : ℤ) - u₂))
  set S := Nat.gcd zt (u₁ + u₂)
  have hRmod : (X₁ ^ 2 + 3 * z * r₁ * X₁ + r₁ ^ 2) % 48 = 1 := by
    rw [← hR4]; exact factor_pow_four_mod_48 ⟨x₁, y₁, h₁⟩ ⟨S, hRS.symm⟩
  have hSmod : (X₂ ^ 2 + 3 * z * r₂ * X₂ + r₂ ^ 2) % 48 = 1 := by
    rw [← hS4]; exact factor_pow_four_mod_48 ⟨x₁, y₁, h₁⟩ ⟨R, by rw [mul_comm]; exact hRS.symm⟩
  have hbound : ∀ A B : ℕ, A ≤ 90 → B ≤ 901 → checkMod48Range (z % 48) A B = true →
      A * z + B ≤ (min R S) ^ 4 := by
    intro A B hA hB hcert
    have hRbd : A * z + B ≤ R ^ 4 := by
      rw [hR4]; exact mod48_quad_lower_bound (by omega) hX₁ hr₁ hA hB hcert hRmod
    have hSbd : A * z + B ≤ S ^ 4 := by
      rw [hS4]; exact mod48_quad_lower_bound (by omega) hX₂ hr₂ hA hB hcert hSmod
    rcases le_total R S with hle | hle
    · rwa [min_eq_left hle]
    · rwa [min_eq_right hle]
  have h72 : (z % 48 = 1 ∨ z % 48 = 5 ∨ z % 48 = 17 ∨ z % 48 = 37) →
      72 * z + 73 ≤ (min R S) ^ 4 := by
    intro hres
    apply hbound 72 73 (by omega) (by omega)
    rcases hres with h | h | h | h <;> rw [h]
    · exact cert_odd_1
    · exact cert_odd_5
    · exact cert_odd_17
    · exact cert_odd_37
  have h63 : (z % 48 = 25 ∨ z % 48 = 41) → 63 * z + 58 ≤ (min R S) ^ 4 := by
    intro hres
    apply hbound 63 58 (by omega) (by omega)
    rcases hres with h | h <;> rw [h]
    · exact cert_odd_25
    · exact cert_odd_41
  refine ⟨hz5, u₁, u₂, hu₁, hu₂, hune, hRS, hcopRS, hR1, hS1, ?_, h72, h63, ?_⟩
  · intro hodd
    have hadm := markov_odd_mod_48_admissible ⟨x₁, y₁, h₁⟩ hodd
    rcases hadm with h | h | h | h | h | h | h | h
    · exact le_trans (by omega : 27 * z + 82 ≤ 72 * z + 73) (h72 (Or.inl h))
    · exact le_trans (by omega : 27 * z + 82 ≤ 72 * z + 73) (h72 (Or.inr (Or.inl h)))
    · exact hbound 27 82 (by omega) (by omega) (h ▸ cert_odd_13)
    · exact le_trans (by omega : 27 * z + 82 ≤ 72 * z + 73) (h72 (Or.inr (Or.inr (Or.inl h))))
    · exact le_trans (by omega : 27 * z + 82 ≤ 63 * z + 58) (h63 (Or.inl h))
    · exact hbound 27 82 (by omega) (by omega) (h ▸ cert_odd_29)
    · exact le_trans (by omega : 27 * z + 82 ≤ 72 * z + 73) (h72 (Or.inr (Or.inr (Or.inr h))))
    · exact le_trans (by omega : 27 * z + 82 ≤ 63 * z + 58) (h63 (Or.inr h))
  · intro hev
    have h32 := markov_even_mod_32 h₁ (Nat.dvd_of_mod_eq_zero hev)
    have h96 := markov_even_mod_96_admissible ⟨x₁, y₁, h₁⟩ hev
    have h2RS : 2 * (R * S) = z := by
      have := (oddPart2_odd_and_mul ⟨x₁, y₁, h₁⟩).2
      simp only [hev, ↓reduceIte] at this
      rw [hRS]
      exact this
    have hcert : checkMod48Range (z % 48) 18 13 = true := by
      have h48 : z % 48 = 2 ∨ z % 48 = 34 := by omega
      rcases h48 with h | h <;> rw [h]
      · exact cert_even_2
      · exact cert_even_34
    exact ⟨h32, h96, h2RS, hbound 18 13 (by omega) (by omega) hcert⟩

/-! ## 4. Parameterized Corollary 1.1 (`MarkovUniqueUpTo (10^300)`) -/

/-- Parameterized exhaustive finite tree-search hypothesis: every Markov number
`z ≤ Zmax` has at most one normalized Markov triple. -/
def MarkovUniqueUpTo (Zmax : ℕ) : Prop :=
  ∀ z : ℕ, z ≤ Zmax → IsUniqueMarkov z

/-- External compute-scale tree certificate hypothesis: every Markov number
`z ≤ 10^300` has at most one normalized Markov triple (externally certified
across 86,518 triples in `m1_verify.py`). -/
def MarkovUniqueUpTo10Pow300 : Prop :=
  MarkovUniqueUpTo (10 ^ 300)

private theorem strip_prime_pow {c p : ℕ} (hc : 1 ≤ c) (hp : Nat.Prime p) :
    ∃ r c' : ℕ, c = c' * p ^ r ∧ ¬ (p ∣ c') ∧ 1 ≤ c' ∧ c' ≤ c := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    by_cases hdvd : p ∣ c
    · rcases hdvd with ⟨q, hq⟩
      have hqpos : 1 ≤ q := by
        by_contra h0
        have : q = 0 := by omega
        subst this
        omega
      have hqlt : q < c := by
        have := hp.two_le
        nlinarith
      rcases ih q hqlt hqpos with ⟨r, c', hqc', hndvd, hc'1, hc'le⟩
      refine ⟨r + 1, c', ?_, hndvd, hc'1, le_trans hc'le (le_of_lt hqlt)⟩
      rw [hq, hqc', pow_succ]
      ring
    · exact ⟨0, c, by simp, hdvd, hc, le_refl c⟩

private theorem min_le_cofactor_of_unitary_split {c' p m R S : ℕ}
    (hp : Nat.Prime p) (hndvd : ¬ (p ∣ c')) (hRS : R * S = c' * p ^ m) (hcop : Nat.Coprime R S) :
    min R S ≤ c' := by
  have hpk : p ^ m ∣ R * S := ⟨c', by rw [hRS, mul_comm]⟩
  have hsplit : p ^ m ∣ R ∨ p ^ m ∣ S := by
    by_cases hpR : p ∣ R
    · left
      have hndS : ¬ (p ∣ S) := fun hpS => hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpR hpS)
      have hcp : Nat.Coprime (p ^ m) S := ((hp.coprime_iff_not_dvd).mpr hndS).pow_left m
      exact hcp.dvd_of_dvd_mul_right hpk
    · right
      have hcp : Nat.Coprime (p ^ m) R := ((hp.coprime_iff_not_dvd).mpr hpR).pow_left m
      exact hcp.dvd_of_dvd_mul_left hpk
  have hpm_pos : 0 < p ^ m := pow_pos hp.pos m
  have hc'_pos : 0 < c' := by
    by_contra h0
    have : c' = 0 := by omega
    subst this
    exact hndvd (dvd_zero p)
  rcases hsplit with ⟨q, hq⟩ | ⟨q, hq⟩
  · have hqS : q * S = c' := by
      have : p ^ m * (q * S) = p ^ m * c' := by
        calc p ^ m * (q * S) = (p ^ m * q) * S := by ring
          _ = R * S := by rw [← hq]
          _ = c' * p ^ m := hRS
          _ = p ^ m * c' := by ring
      exact Nat.mul_left_cancel hpm_pos this
    have hSle : S ≤ c' := Nat.le_of_dvd hc'_pos ⟨q, by rw [← hqS, mul_comm]⟩
    exact le_trans (min_le_right R S) hSle
  · have hqR : R * q = c' := by
      have : p ^ m * (R * q) = p ^ m * c' := by
        calc p ^ m * (R * q) = R * (p ^ m * q) := by ring
          _ = R * S := by rw [← hq]
          _ = c' * p ^ m := hRS
          _ = p ^ m * c' := by ring
      exact Nat.mul_left_cancel hpm_pos this
    have hRle : R ≤ c' := Nat.le_of_dvd hc'_pos ⟨q, hqR.symm⟩
    exact le_trans (min_le_left R S) hRle

/-- General parameterized odd cofactor unicity from Theorem 1 + `MarkovUniqueUpTo Zmax`. -/
theorem cofactor_unicity_of_bound_odd {Zmax Cmax : ℕ}
    (huniq : MarkovUniqueUpTo Zmax) (hcap : Cmax ^ 4 < 27 * Zmax + 82)
    {c p k : ℕ} (hp : Nat.Prime p) (hc1 : 1 ≤ c) (hc : c ≤ Cmax)
    (hodd : (c * p ^ k) % 2 = 1) :
    IsUniqueMarkov (c * p ^ k) := by
  intro x₁ y₁ x₂ y₂ h₁ h₂
  by_contra hne
  have hpair : (x₁, y₁) ≠ (x₂, y₂) := fun h => hne ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  rcases strip_prime_pow hc1 hp with ⟨r, c', hcc', hndvd, hc'1, hc'le⟩
  have hzeq : c * p ^ k = c' * p ^ (k + r) := by
    rw [hcc', pow_add]; ring
  by_cases hc'_eq1 : c' = 1
  · rw [hc'_eq1, one_mul] at hzeq
    rw [hzeq] at h₁ h₂
    exact hne (markov_unique_prime_pow hp x₁ y₁ x₂ y₂ h₁ h₂)
  · rcases theorem1_odd_unitary_bound h₁ h₂ hpair hodd with ⟨R, S, hRS, hcop, _, _, hbd⟩
    rw [hzeq] at hRS
    have hmin : min R S ≤ c' := min_le_cofactor_of_unitary_split hp hndvd hRS hcop
    have hmin_cap : min R S ≤ Cmax := le_trans hmin (le_trans hc'le hc)
    have hpow : (min R S) ^ 4 ≤ Cmax ^ 4 := Nat.pow_le_pow_left hmin_cap 4
    have hzle : c * p ^ k ≤ Zmax := by omega
    exact hne (huniq (c * p ^ k) hzle x₁ y₁ x₂ y₂ h₁ h₂)

/-- General parameterized even cofactor unicity from Theorem 1 + `MarkovUniqueUpTo Zmax`. -/
theorem cofactor_unicity_of_bound_even {Zmax Cmax : ℕ}
    (huniq : MarkovUniqueUpTo Zmax) (hcap : Cmax ^ 4 < 18 * Zmax + 13)
    {c p k : ℕ} (hp : Nat.Prime p) (hc1 : 1 ≤ c) (hc : c ≤ Cmax) :
    IsUniqueMarkov (2 * c * p ^ k) := by
  intro x₁ y₁ x₂ y₂ h₁ h₂
  by_contra hne
  have hpair : (x₁, y₁) ≠ (x₂, y₂) := fun h => hne ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  rcases strip_prime_pow hc1 hp with ⟨r, c', hcc', hndvd, hc'1, hc'le⟩
  have hzeq : 2 * c * p ^ k = 2 * (c' * p ^ (k + r)) := by
    rw [hcc', pow_add]; ring
  by_cases hc'_eq1 : c' = 1
  · rw [hc'_eq1, one_mul] at hzeq
    rw [hzeq] at h₁ h₂
    exact hne (markov_unique_two_mul_prime_pow hp x₁ y₁ x₂ y₂ h₁ h₂)
  · have hev : (2 * c * p ^ k) % 2 = 0 := by omega
    rcases theorem1_even_unitary_bound h₁ h₂ hpair hev with ⟨_, _, R, S, h2RS, hcop, _, _, hbd⟩
    have hRS : R * S = c' * p ^ (k + r) := by
      rw [hzeq] at h2RS
      exact Nat.mul_left_cancel (by omega : 0 < 2) h2RS
    have hmin : min R S ≤ c' := min_le_cofactor_of_unitary_split hp hndvd hRS hcop
    have hmin_cap : min R S ≤ Cmax := le_trans hmin (le_trans hc'le hc)
    have hpow : (min R S) ^ 4 ≤ Cmax ^ 4 := Nat.pow_le_pow_left hmin_cap 4
    have hzle : 2 * c * p ^ k ≤ Zmax := by omega
    exact hne (huniq (2 * c * p ^ k) hzle x₁ y₁ x₂ y₂ h₁ h₂)

/-- **Corollary 1.1 (Odd `c * p^k`, `1 ≤ c ≤ 2 · 10^75`):** Parameterized on the
external compute-scale tree certificate `MarkovUniqueUpTo10Pow300` (externally certified in `m1_verify.py`),
every odd Markov number `z = c * p^k` (`p` odd prime, `k ≥ 1`, `1 ≤ c ≤ 2 · 10^75`) is unique. -/
theorem corollary1_1_odd (huniq : MarkovUniqueUpTo10Pow300)
    {c p k : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hc1 : 1 ≤ c) (hc : c ≤ 2 * 10 ^ 75) (hodd : (c * p ^ k) % 2 = 1) :
    IsUniqueMarkov (c * p ^ k) := by
  have _ := hp2
  have _ := hk
  have hcap : (2 * 10 ^ 75) ^ 4 < 27 * 10 ^ 300 + 82 := by
    have hpow : (2 * 10 ^ 75 : ℕ) ^ 4 = 16 * 10 ^ 300 := by
      calc (2 * 10 ^ 75 : ℕ) ^ 4 = 2 ^ 4 * (10 ^ 75) ^ 4 := mul_pow 2 (10 ^ 75) 4
        _ = 16 * 10 ^ (75 * 4) := by rw [← pow_mul]; congr 1
        _ = 16 * 10 ^ 300 := by rw [show 75 * 4 = 300 by decide]
    rw [hpow]
    have hpos : 0 < (10 : ℕ) ^ 300 := pow_pos (by decide) 300
    generalize (10 : ℕ) ^ 300 = N at hpos ⊢
    omega
  exact cofactor_unicity_of_bound_odd huniq hcap hp hc1 hc hodd

/-- **Corollary 1.1 (Even `2 * c * p^k`, `1 ≤ c ≤ 2 · 10^75`):** Parameterized on
`MarkovUniqueUpTo10Pow300`, every even Markov number `z = 2 * c * p^k`
(`p` odd prime, `k ≥ 1`, `1 ≤ c ≤ 2 · 10^75`) is unique. -/
theorem corollary1_1_even (huniq : MarkovUniqueUpTo10Pow300)
    {c p k : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2) (hk : 1 ≤ k)
    (hc1 : 1 ≤ c) (hc : c ≤ 2 * 10 ^ 75) :
    IsUniqueMarkov (2 * c * p ^ k) := by
  have _ := hp2
  have _ := hk
  have hcap : (2 * 10 ^ 75) ^ 4 < 18 * 10 ^ 300 + 13 := by
    have hpow : (2 * 10 ^ 75 : ℕ) ^ 4 = 16 * 10 ^ 300 := by
      calc (2 * 10 ^ 75 : ℕ) ^ 4 = 2 ^ 4 * (10 ^ 75) ^ 4 := mul_pow 2 (10 ^ 75) 4
        _ = 16 * 10 ^ (75 * 4) := by rw [← pow_mul]; congr 1
        _ = 16 * 10 ^ 300 := by rw [show 75 * 4 = 300 by decide]
    rw [hpow]
    have hpos : 0 < (10 : ℕ) ^ 300 := pow_pos (by decide) 300
    generalize (10 : ℕ) ^ 300 = N at hpos ⊢
    omega
  exact cofactor_unicity_of_bound_even huniq hcap hp hc1 hc

end MarkovUnicity
