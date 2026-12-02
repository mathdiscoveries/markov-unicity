/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MarkovUnicity.Basic
public import MarkovUnicity.UnitaryBounds
public import MarkovUnicity.CompanionWidth
public import MarkovUnicity.GeneralizedMarkov

import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic

/-!
# Kernel-Checked Non-Vacuity Witnesses, Conditional Receipts, and Definition Tests (`MarkovUnicity.Sanity`)

Provides:
1. Pure-kernel Lucas primality certificate for `8269589` (witnessing `3 * 13782649 - 2 = 5 * 8269589`)
   and elementary proof of `MarkovUniqueUpTo 5`;
2. Constructive non-vacuity witnesses for every binder-bearing unconditional and Ticket-52
   compared theorem in `Challenge.lean`;
3. Exact `L ↔ ¬ FrobeniusMarkovUnicity` conditional-on-open-problem receipts for the three
   collision-obstruction theorems (`markov_collision_vieta_quadratic`,
   `theorem1_unitary_collision_bounds`, `theorem2_2_companion_splits`);
4. Affirmative and negative/mutant tests for every public `def` and `structure` in `Challenge.lean`.

Zero `sorry`, zero `native_decide`, standard axioms only. Generated and checked by AI systems.
-/

@[expose] public section

namespace MarkovUnicity.Sanity

open MarkovUnicity

/-! ## 1. Internal Pure-Kernel Helpers (Lucas Primality & Small Witnesses) -/

private def evalBits : List Bool → ℕ
  | [] => 0
  | false :: bs => 2 * evalBits bs
  | true :: bs => 2 * evalBits bs + 1

private def stepMod (a m : ℕ) : Bool → ℕ → ℕ
  | false, r => (r * r) % m
  | true, r => ((r * r) % m * a) % m

private def powModBits (a m : ℕ) : List Bool → ℕ
  | [] => 1 % m
  | b :: bs => stepMod a m b (powModBits a m bs)

private theorem markov_triple_1_1_2 : IsMarkovTriple 1 1 2 :=
  ⟨by omega, by omega, by omega, by norm_num⟩

private theorem markov_triple_1_2_5 : IsMarkovTriple 1 2 5 :=
  ⟨by omega, by omega, by omega, by norm_num⟩

private theorem markov_triple_1_5_13 : IsMarkovTriple 1 5 13 :=
  ⟨by omega, by omega, by omega, by norm_num⟩

private theorem markov_triple_1_13_34 : IsMarkovTriple 1 13 34 :=
  ⟨by omega, by omega, by omega, by norm_num⟩

private theorem markov_triple_34_135137_13782649 : IsMarkovTriple 34 135137 13782649 :=
  ⟨by omega, by omega, by omega, by norm_num⟩

private theorem nonFibNonPell_13782649 : IsNonFibNonPell 13782649 := by
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · rcases le_or_gt k 30818940 with hle | hgt
    · nlinarith
    · have : 30818941 ≤ k := by omega
      nlinarith
  · rcases le_or_gt k 19491609 with hle | hgt
    · nlinarith
    · have : 19491610 ≤ k := by omega
      nlinarith

/-! ## 2. Affirmative & Negative Definition Tests (Every Public `def` / `structure` in `Challenge.lean`) -/

theorem isMarkovTriple_pos : IsMarkovTriple 1 2 5 :=
  markov_triple_1_2_5

theorem isMarkovTriple_neg : ¬ IsMarkovTriple 1 2 3 := by
  rintro ⟨_, _, _, heq⟩
  norm_num at heq

theorem isMarkovNumber_pos : IsMarkovNumber 5 :=
  ⟨1, 2, markov_triple_1_2_5⟩

theorem isMarkovNumber_neg : ¬ IsMarkovNumber 3 :=
  markov_not_three

theorem isUniqueMarkov_pos : IsUniqueMarkov 5 := by
  intro x₁ y₁ x₂ y₂ h₁ h₂
  have ⟨a, b⟩ := markov_eq_five_iff.mp h₁
  have ⟨c, d⟩ := markov_eq_five_iff.mp h₂
  exact ⟨a.trans c.symm, b.trans d.symm⟩

/-- Mutant check: `IsUniqueMarkov z` means *at most one* triple has maximum `z`,
not that a triple exists (`z = 3` is vacuously unique while not a Markov number). -/
theorem isUniqueMarkov_neg : ¬ (∀ z : ℕ, IsUniqueMarkov z → IsMarkovNumber z) := by
  intro h
  exact markov_not_three (h 3 fun x₁ y₁ _ _ h₁ _ => absurd ⟨x₁, y₁, h₁⟩ markov_not_three)

theorem oddPart2_pos : oddPart2 34 = 17 := by decide

theorem oddPart2_neg : oddPart2 34 ≠ 34 := by decide

theorem isCharRoot_pos : IsCharRoot 1 2 5 2 :=
  ⟨by omega, by omega, rfl, Or.inr rfl⟩

theorem isCharRoot_neg : ¬ IsCharRoot 1 2 5 1 := by
  rintro ⟨_, _, hsq, _⟩
  unfold Nat.ModEq at hsq
  norm_num at hsq

theorem mat2_pos : (⟨2, 1, 1, 1⟩ : Mat2).a = 2 := rfl

theorem mat2_neg : (⟨2, 1, 1, 1⟩ : Mat2) ≠ ⟨1, 0, 0, 1⟩ := by decide

theorem mat2_mul_pos : Mat2.mul Mat2.cohnA Mat2.cohnB = ⟨12, 5, 7, 3⟩ := by decide

theorem mat2_mul_neg : Mat2.mul Mat2.cohnA Mat2.cohnB ≠ Mat2.cohnA := by decide

theorem mat2_tr_pos : Mat2.tr Mat2.cohnA = 3 := rfl

theorem mat2_tr_neg : Mat2.tr Mat2.cohnA ≠ 2 := by decide

theorem mat2_isSL2_pos : Mat2.IsSL2 Mat2.cohnA := by
  unfold Mat2.IsSL2 Mat2.cohnA; norm_num

theorem mat2_isSL2_neg : ¬ Mat2.IsSL2 ⟨2, 0, 0, 2⟩ := by
  unfold Mat2.IsSL2; norm_num

theorem mat2_cohnA_pos : Mat2.cohnA.b = 1 := rfl

theorem mat2_cohnA_neg : Mat2.cohnA ≠ Mat2.cohnB := by decide

theorem mat2_cohnB_pos : Mat2.cohnB.b = 2 := rfl

theorem mat2_cohnB_neg : Mat2.cohnB ≠ Mat2.cohnA := by decide

theorem cohnFrom_pos : (cohnFrom Mat2.cohnA Mat2.cohnB []).1 = Mat2.cohnA := rfl

theorem cohnFrom_neg : (cohnFrom Mat2.cohnA Mat2.cohnB [false]).2 ≠ Mat2.cohnB := by decide

theorem cohnInv_pos : CohnInv Mat2.cohnA Mat2.cohnB := cohnInv_base

theorem cohnInv_neg : ¬ CohnInv ⟨0, 0, 0, 0⟩ Mat2.cohnB := by
  rintro ⟨hdet, _⟩
  unfold Mat2.IsSL2 at hdet
  norm_num at hdet

theorem markovUniqueUpTo_pos : MarkovUniqueUpTo 5 := by
  intro z hz x₁ y₁ x₂ y₂ h₁ h₂
  have hzpos := (markov_pos h₁).2.2
  have hcases : z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · have ⟨a, b⟩ := markov_eq_one_iff.mp h₁
    have ⟨c, d⟩ := markov_eq_one_iff.mp h₂
    exact ⟨a.trans c.symm, b.trans d.symm⟩
  · have ⟨a, b⟩ := markov_eq_two_iff.mp h₁
    have ⟨c, d⟩ := markov_eq_two_iff.mp h₂
    exact ⟨a.trans c.symm, b.trans d.symm⟩
  · exact absurd ⟨x₁, y₁, h₁⟩ markov_not_three
  · exact absurd ⟨x₁, y₁, h₁⟩ markov_not_four
  · have ⟨a, b⟩ := markov_eq_five_iff.mp h₁
    have ⟨c, d⟩ := markov_eq_five_iff.mp h₂
    exact ⟨a.trans c.symm, b.trans d.symm⟩

/-- Mutant check: `MarkovUniqueUpTo 5` certifies unicity up to `5`, without bounding
all Markov numbers by `5` (witnessed by `(1, 5, 13)`). -/
theorem markovUniqueUpTo_neg : ¬ (MarkovUniqueUpTo 5 → ∀ z : ℕ, IsMarkovNumber z → z ≤ 5) := by
  intro h
  have hle : 13 ≤ 5 := h markovUniqueUpTo_pos 13 ⟨1, 5, markov_triple_1_5_13⟩
  omega

theorem companionM_pos : companionM 1 2 5 = 1 := rfl

theorem companionM_neg : companionM 1 2 5 ≠ 2 := by decide

theorem companionD_pos : companionD 1 5 = 12 := rfl

theorem companionD_neg : companionD 1 5 ≠ 4 := by decide

theorem companionS_pos : companionS 1 5 = 18 := rfl

theorem companionS_neg : companionS 1 5 ≠ 6 := by decide

theorem isNonFibNonPell_pos : IsNonFibNonPell 14701 :=
  witness_14701_theorem2_3.2.1

theorem isNonFibNonPell_neg : ¬ IsNonFibNonPell 5 := by
  rintro ⟨hF, _⟩
  exact hF 11 (by norm_num)

theorem isGenMarkov_pos : IsGenMarkov 1 4 2 3 3 := by
  unfold IsGenMarkov; norm_num

theorem isGenMarkov_neg : ¬ IsGenMarkov 1 4 1 1 1 := by
  unfold IsGenMarkov; norm_num

theorem isPosOrderedGenMarkov_pos : IsPosOrderedGenMarkov 1 5 1 2 2 :=
  ⟨by omega, by omega, by omega, by unfold IsGenMarkov; norm_num⟩

theorem isPosOrderedGenMarkov_neg : ¬ IsPosOrderedGenMarkov 1 5 2 1 2 := by
  rintro ⟨_, hxy, _⟩; omega

theorem isStrictGenMarkov_pos : IsStrictGenMarkov 1 4 3 47 123 :=
  theorem3_1_single_tree_123.2.1

theorem isStrictGenMarkov_neg : ¬ IsStrictGenMarkov 1 5 1 2 2 := by
  rintro ⟨_, _, hyz, _⟩; omega

theorem sortTriple_pos : sortTriple 3 1 2 = (1, 2, 3) := by decide

theorem sortTriple_neg : sortTriple 3 1 2 ≠ (3, 1, 2) := by decide

theorem vietaFlipStep_pos : VietaFlipStep 1 (2, 2, 3) (1, 2, 2) :=
  Or.inr (Or.inr ⟨by norm_num, by decide⟩)

theorem vietaFlipStep_neg : ¬ VietaFlipStep 1 (1, 2, 2) (1, 1, 1) := by
  rintro (⟨_, h⟩ | ⟨hpos, _⟩ | ⟨hpos, _⟩)
  · exact absurd h (by decide)
  · norm_num at hpos
  · norm_num at hpos

theorem vietaDescendStep_pos : VietaDescendStep 1 (2, 2, 3) (1, 2, 2) :=
  ⟨vietaFlipStep_pos, by norm_num⟩

theorem vietaDescendStep_neg : ¬ VietaDescendStep 1 (1, 2, 2) (2, 2, 3) := by
  rintro ⟨_, hsum⟩; norm_num at hsum

theorem vietaDescends_pos : VietaDescends 1 (2, 2, 3) (1, 2, 2) :=
  Relation.ReflTransGen.single vietaDescendStep_pos

theorem isVietaRoot_pos : IsVietaRoot 1 (1, 2, 2) := by
  rcases theorem3_2_b5_single_root (y := 4) (by omega) with ⟨_, _, _, _, _, hroot⟩
  exact hroot

theorem vietaDescends_neg : ¬ VietaDescends 1 (1, 2, 2) (2, 2, 3) := by
  intro h
  have hcases : ∀ t : ℤ × ℤ × ℤ, VietaDescends 1 (1, 2, 2) t → t = (1, 2, 2) := by
    intro t ht
    unfold VietaDescends at ht
    induction ht with
    | refl => rfl
    | tail _ hs ih =>
      rw [ih] at hs
      exact absurd hs (isVietaRoot_pos _)
  exact absurd (hcases (2, 2, 3) h) (by decide)

theorem isVietaRoot_neg : ¬ IsVietaRoot 1 (2, 2, 3) :=
  fun h => h (1, 2, 2) vietaDescendStep_pos

theorem chebV_pos : chebV 5 = 123 := by decide

theorem chebV_neg : chebV 5 ≠ 122 := by decide

theorem zA3_pos : zA3 1 = 542 := by decide

theorem zA3_neg : zA3 1 ≠ 541 := by decide

theorem bA3_pos : bA3 1 = 202821 := by decide

theorem bA3_neg : bA3 1 ≠ 0 := by decide

/-! ## 3. Non-Vacuity Witnesses (Unconditional & Ticket-52 Compared Theorems) -/

theorem cohnFrom_inv_nonvacuous :
    ∃ _ : List Bool, True :=
  ⟨[], trivial⟩

theorem markov_exists_cohn_nonvacuous :
    ∃ x y z : ℕ, ∃ _ : IsMarkovTriple x y z, ∃ _ : 5 ≤ z, True :=
  ⟨1, 2, 5, markov_triple_1_2_5, by omega, trivial⟩

theorem cohn_middle_injective_nonvacuous :
    ∃ ps₁ ps₂ : List Bool,
      ∃ _ : Mat2.mul (cohnFrom Mat2.cohnA Mat2.cohnB ps₁).1 (cohnFrom Mat2.cohnA Mat2.cohnB ps₁).2 =
            Mat2.mul (cohnFrom Mat2.cohnA Mat2.cohnB ps₂).1 (cohnFrom Mat2.cohnA Mat2.cohnB ps₂).2,
      True :=
  ⟨[], [], rfl, trivial⟩

theorem cohn_node_charRoot_nonvacuous :
    ∃ _ : List Bool, True :=
  ⟨[], trivial⟩

theorem markov_exists_charRoot_nonvacuous :
    ∃ x y z : ℕ, ∃ _ : IsMarkovTriple x y z, ∃ _ : 5 ≤ z, True :=
  ⟨1, 2, 5, markov_triple_1_2_5, by omega, trivial⟩

theorem markov_charRoot_unique_nonvacuous :
    ∃ x y z u₁ u₂ : ℕ, ∃ _ : IsMarkovTriple x y z,
      ∃ _ : IsCharRoot x y z u₁, ∃ _ : IsCharRoot x y z u₂, True :=
  ⟨1, 2, 5, 2, 2, markov_triple_1_2_5, isCharRoot_pos, isCharRoot_pos, trivial⟩

theorem markov_triple_unique_of_charRoot_nonvacuous :
    ∃ x₁ y₁ x₂ y₂ z u : ℕ, ∃ _ : IsMarkovTriple x₁ y₁ z, ∃ _ : IsMarkovTriple x₂ y₂ z,
      ∃ _ : 5 ≤ z, ∃ _ : IsCharRoot x₁ y₁ z u, ∃ _ : IsCharRoot x₂ y₂ z u, True :=
  ⟨1, 2, 1, 2, 5, 2, markov_triple_1_2_5, markov_triple_1_2_5, by omega,
    isCharRoot_pos, isCharRoot_pos, trivial⟩

theorem markov_pairwise_coprime_nonvacuous :
    ∃ x y z : ℕ, ∃ _ : IsMarkovTriple x y z, True :=
  ⟨1, 2, 5, markov_triple_1_2_5, trivial⟩

theorem markov_odd_prime_dvd_mod_four_nonvacuous :
    ∃ x y z : ℕ, ∃ _ : IsMarkovTriple x y z, ∃ p : ℕ, ∃ _ : Nat.Prime p,
      ∃ _ : p ≠ 2, ∃ _ : p ∣ x ∨ p ∣ y ∨ p ∣ z, True :=
  ⟨1, 2, 5, markov_triple_1_2_5, 5, by norm_num, by omega, Or.inr (Or.inr (dvd_refl 5)), trivial⟩

theorem markov_number_mod_four_nonvacuous :
    ∃ z : ℕ, ∃ _ : IsMarkovNumber z, True :=
  ⟨5, isMarkovNumber_pos, trivial⟩

theorem markov_number_even_mod_32_nonvacuous :
    ∃ z : ℕ, ∃ _ : IsMarkovNumber z, ∃ _ : 2 ∣ z, True :=
  ⟨2, ⟨1, 1, markov_triple_1_1_2⟩, dvd_refl 2, trivial⟩

theorem markov_unique_prime_pow_nonvacuous :
    ∃ p k : ℕ, ∃ _ : Nat.Prime p, ∃ x₁ y₁ x₂ y₂ : ℕ,
      ∃ _ : IsMarkovTriple x₁ y₁ (p ^ k), ∃ _ : IsMarkovTriple x₂ y₂ (p ^ k), True :=
  ⟨5, 1, by norm_num, 1, 2, 1, 2, by simpa using markov_triple_1_2_5,
    by simpa using markov_triple_1_2_5, trivial⟩

theorem markov_unique_two_mul_prime_pow_nonvacuous :
    ∃ p k : ℕ, ∃ _ : Nat.Prime p, ∃ x₁ y₁ x₂ y₂ : ℕ,
      ∃ _ : IsMarkovTriple x₁ y₁ (2 * p ^ k), ∃ _ : IsMarkovTriple x₂ y₂ (2 * p ^ k), True :=
  ⟨17, 1, by norm_num, 1, 13, 1, 13, by simpa using markov_triple_1_13_34,
    by simpa using markov_triple_1_13_34, trivial⟩

theorem cofactor_unicity_of_bound_odd_nonvacuous :
    ∃ Zmax Cmax : ℕ, ∃ _ : MarkovUniqueUpTo Zmax, ∃ _ : Cmax ^ 4 < 27 * Zmax + 82,
      ∃ c p k : ℕ, ∃ _ : Nat.Prime p, ∃ _ : 1 ≤ c, ∃ _ : c ≤ Cmax,
      ∃ _ : (c * p ^ k) % 2 = 1, ∃ x₁ y₁ x₂ y₂ : ℕ,
      ∃ _ : IsMarkovTriple x₁ y₁ (c * p ^ k), ∃ _ : IsMarkovTriple x₂ y₂ (c * p ^ k), True :=
  ⟨5, 1, markovUniqueUpTo_pos, by decide, 1, 5, 1, by norm_num, by omega, by omega,
    by decide, 1, 2, 1, 2, by simpa using markov_triple_1_2_5,
    by simpa using markov_triple_1_2_5, trivial⟩

theorem cofactor_unicity_of_bound_even_nonvacuous :
    ∃ Zmax Cmax : ℕ, ∃ _ : MarkovUniqueUpTo Zmax, ∃ _ : Cmax ^ 4 < 18 * Zmax + 13,
      ∃ c p k : ℕ, ∃ _ : Nat.Prime p, ∃ _ : 1 ≤ c, ∃ _ : c ≤ Cmax,
      ∃ x₁ y₁ x₂ y₂ : ℕ,
      ∃ _ : IsMarkovTriple x₁ y₁ (2 * c * p ^ k),
      ∃ _ : IsMarkovTriple x₂ y₂ (2 * c * p ^ k), True :=
  ⟨5, 1, markovUniqueUpTo_pos, by decide, 1, 5, 0, by norm_num, by omega, by omega,
    1, 1, 1, 1, by simpa using markov_triple_1_1_2,
    by simpa using markov_triple_1_1_2, trivial⟩

/-- Ticket-52 non-vacuity witness for `corollary1_1_odd` (leaving out the cited external
compute-scale hypothesis `MarkovUniqueUpTo10Pow300`). -/
theorem corollary1_1_odd_nonvacuous :
    ∃ c p k : ℕ, ∃ _ : Nat.Prime p, ∃ _ : p ≠ 2, ∃ _ : 1 ≤ k,
      ∃ _ : 1 ≤ c, ∃ _ : c ≤ 2 * 10 ^ 75, ∃ _ : (c * p ^ k) % 2 = 1,
      ∃ x₁ y₁ x₂ y₂ : ℕ,
      ∃ _ : IsMarkovTriple x₁ y₁ (c * p ^ k),
      ∃ _ : IsMarkovTriple x₂ y₂ (c * p ^ k), True :=
  ⟨1, 5, 1, by norm_num, by omega, by omega, by omega, by norm_num, by decide,
    1, 2, 1, 2, by simpa using markov_triple_1_2_5,
    by simpa using markov_triple_1_2_5, trivial⟩

/-- Ticket-52 non-vacuity witness for `corollary1_1_even` (leaving out the cited external
compute-scale hypothesis `MarkovUniqueUpTo10Pow300`). -/
theorem corollary1_1_even_nonvacuous :
    ∃ c p k : ℕ, ∃ _ : Nat.Prime p, ∃ _ : p ≠ 2, ∃ _ : 1 ≤ k,
      ∃ _ : 1 ≤ c, ∃ _ : c ≤ 2 * 10 ^ 75,
      ∃ x₁ y₁ x₂ y₂ : ℕ,
      ∃ _ : IsMarkovTriple x₁ y₁ (2 * c * p ^ k),
      ∃ _ : IsMarkovTriple x₂ y₂ (2 * c * p ^ k), True :=
  ⟨1, 17, 1, by norm_num, by omega, by omega, by omega, by norm_num,
    1, 13, 1, 13, by simpa using markov_triple_1_13_34,
    by simpa using markov_triple_1_13_34, trivial⟩

theorem theorem2_1_companion_bounds_nonvacuous :
    ∃ x y z : ℕ, ∃ _ : IsMarkovTriple x y z, ∃ _ : 13 ≤ z, True :=
  ⟨1, 5, 13, markov_triple_1_5_13, by omega, trivial⟩

theorem nonFibNonPell_x_ge_five_nonvacuous :
    ∃ x y z : ℕ, ∃ _ : IsMarkovTriple x y z, ∃ _ : 13 ≤ z, ∃ _ : IsNonFibNonPell z, True :=
  ⟨29, 169, 14701, witness_14701_theorem2_3.1, by omega, witness_14701_theorem2_3.2.1, trivial⟩

theorem theorem2_3_minus_width_bound_nonvacuous :
    ∃ x₁ y₁ x₂ y₂ z : ℕ, ∃ _ : IsMarkovTriple x₁ y₁ z, ∃ _ : IsMarkovTriple x₂ y₂ z,
      ∃ _ : 13 ≤ z, ∃ _ : IsNonFibNonPell z, True :=
  ⟨29, 169, 29, 169, 14701, witness_14701_theorem2_3.1, witness_14701_theorem2_3.1,
    by omega, witness_14701_theorem2_3.2.1, trivial⟩

theorem theorem2_3_unicity_three_z_sub_two_eq_five_prime_pow_nonvacuous :
    ∃ z q e : ℕ, ∃ _ : 13 ≤ z, ∃ _ : z % 2 = 1, ∃ _ : IsNonFibNonPell z,
      ∃ _ : Nat.Prime q, ∃ _ : q ≠ 2, ∃ _ : 1 ≤ e, ∃ _ : 3 * z - 2 = 5 * q ^ e,
      ∃ x₁ y₁ x₂ y₂ : ℕ,
      ∃ _ : IsMarkovTriple x₁ y₁ z, ∃ _ : IsMarkovTriple x₂ y₂ z, True := by
  have powModBits_cast : ∀ (a m : ℕ) (bs : List Bool),
      ((powModBits a m bs : ℕ) : ZMod m) = (a : ZMod m) ^ (evalBits bs) := by
    intro a m bs
    induction bs with
    | nil => simp [powModBits, evalBits, ZMod.natCast_mod]
    | cons b bs ih =>
      cases b
      · simp only [powModBits, stepMod, evalBits, ZMod.natCast_mod, Nat.cast_mul, ih, two_mul, pow_add]
      · simp only [powModBits, stepMod, evalBits, ZMod.natCast_mod, Nat.cast_mul, ih, two_mul, pow_add, pow_one]
  have zmod_pow_eq_one_of_bits : ∀ {a m e : ℕ} (bs : List Bool),
      evalBits bs = e → powModBits a m bs = 1 → (a : ZMod m) ^ e = 1 := by
    intro a m e bs he hv
    rw [← he, ← powModBits_cast, hv, Nat.cast_one]
  have zmod_pow_ne_one_of_bits : ∀ {a m e : ℕ} (bs : List Bool),
      evalBits bs = e → 1 < m → powModBits a m bs < m → powModBits a m bs ≠ 1 →
      (a : ZMod m) ^ e ≠ 1 := by
    intro a m e bs he hm hlt hne h
    have hv := congrArg ZMod.val h
    rw [← he, ← powModBits_cast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt,
      show (1 : ZMod m) = ((1 : ℕ) : ZMod m) from Nat.cast_one.symm,
      ZMod.val_natCast, Nat.mod_eq_of_lt hm] at hv
    exact hne hv
  have prime_48079 : Nat.Prime 48079 := by
    refine lucas_primality 48079 ((6 : ℕ) : ZMod 48079) ?_ ?_
    · exact zmod_pow_eq_one_of_bits
        [false, true, true, true, false, false, true, true, true, true, false, true, true, true, false, true]
        (by decide) (by decide)
    · intro q hq hdvd
      have hfac : 48079 - 1 = 2 * 3 ^ 2 * 2671 := by decide
      rw [hfac] at hdvd
      have h3 : Nat.Prime 3 := by norm_num
      have h2671 : Nat.Prime 2671 := by norm_num
      have hqcases : q = 2 ∨ q = 3 ∨ q = 2671 := by
        rcases hq.dvd_mul.mp hdvd with h1 | h2
        · rcases hq.dvd_mul.mp h1 with h2d | h3d
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2d)
          · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq h3).mp (hq.dvd_of_dvd_pow h3d)))
        · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq h2671).mp h2))
      rcases hqcases with rfl | rfl | rfl
      · exact zmod_pow_ne_one_of_bits
          [true, true, true, false, false, true, true, true, true, false, true, true, true, false, true]
          (by decide) (by decide) (by decide) (by decide)
      · exact zmod_pow_ne_one_of_bits
          [false, true, false, true, true, false, false, true, false, true, true, true, true, true]
          (by decide) (by decide) (by decide) (by decide)
      · exact zmod_pow_ne_one_of_bits
          [false, true, false, false, true]
          (by decide) (by decide) (by decide) (by decide)
  have prime_8269589 : Nat.Prime 8269589 := by
    refine lucas_primality 8269589 ((2 : ℕ) : ZMod 8269589) ?_ ?_
    · exact zmod_pow_eq_one_of_bits
        [false, false, true, false, true, false, false, false, true, true, true, true, false, true,
         false, false, false, true, true, true, true, true, true]
        (by decide) (by decide)
    · intro q hq hdvd
      have hfac : 8269589 - 1 = 2 ^ 2 * 43 * 48079 := by decide
      rw [hfac] at hdvd
      have h43 : Nat.Prime 43 := by norm_num
      have hqcases : q = 2 ∨ q = 43 ∨ q = 48079 := by
        rcases hq.dvd_mul.mp hdvd with h1 | h2
        · rcases hq.dvd_mul.mp h1 with h2d | h43d
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2d))
          · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq h43).mp h43d))
        · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq prime_48079).mp h2))
      rcases hqcases with rfl | rfl | rfl
      · exact zmod_pow_ne_one_of_bits
          [false, true, false, true, false, false, false, true, true, true, true, false, true,
           false, false, false, true, true, true, true, true, true]
          (by decide) (by decide) (by decide) (by decide)
      · exact zmod_pow_ne_one_of_bits
          [false, false, true, true, true, true, false, false, true, true, true, true, false,
           true, true, true, false, true]
          (by decide) (by decide) (by decide) (by decide)
      · exact zmod_pow_ne_one_of_bits
          [false, false, true, true, false, true, false, true]
          (by decide) (by decide) (by decide) (by decide)
  exact ⟨13782649, 8269589, 1, by omega, by norm_num, nonFibNonPell_13782649, prime_8269589,
    by omega, by omega, by norm_num, 34, 135137, 34, 135137,
    markov_triple_34_135137_13782649, markov_triple_34_135137_13782649, trivial⟩

theorem theorem2_3_unicity_three_z_add_two_eq_five_prime_pow_nonvacuous :
    ∃ z q e : ℕ, ∃ _ : 459 ≤ z, ∃ _ : z % 2 = 1, ∃ _ : IsNonFibNonPell z,
      ∃ _ : Nat.Prime q, ∃ _ : q ≠ 2, ∃ _ : 1 ≤ e, ∃ _ : 3 * z + 2 = 5 * q ^ e,
      ∃ x₁ y₁ x₂ y₂ : ℕ,
      ∃ _ : IsMarkovTriple x₁ y₁ z, ∃ _ : IsMarkovTriple x₂ y₂ z, True :=
  ⟨14701, 8821, 1, by omega, by norm_num, witness_14701_theorem2_3.2.1, by norm_num,
    by omega, by omega, by norm_num, 29, 169, 29, 169,
    witness_14701_theorem2_3.1, witness_14701_theorem2_3.1, trivial⟩

theorem genMarkov_rescale_iff_nonvacuous :
    ∃ a : ℤ, ∃ _ : a ≠ 0, ∃ _b _x _y _z : ℤ, True :=
  ⟨3, by decide, 0, 1, 2, 5, trivial⟩

theorem vietaDescends_preserves_nonvacuous :
    ∃ a b : ℤ, ∃ t₁ t₂ : ℤ × ℤ × ℤ,
      ∃ _ : IsPosOrderedGenMarkov a b t₁.1 t₁.2.1 t₁.2.2,
      ∃ _ : VietaDescends a t₁ t₂, True :=
  ⟨1, 5, (1, 2, 2), (1, 2, 2), isPosOrderedGenMarkov_pos, Relation.ReflTransGen.refl, trivial⟩

theorem theorem3_1_chebyshev_multiplicity_nonvacuous :
    ∃ n : ℕ, ∃ _ : 5 ≤ n, True :=
  ⟨5, le_refl 5, trivial⟩

theorem theorem3_2_parabolic_family_nonvacuous :
    ∃ m y : ℤ, ∃ _ : 1 ≤ m, ∃ _ : m + 3 ≤ y, True :=
  ⟨1, 4, by omega, by omega, trivial⟩

theorem theorem3_2_b5_single_root_nonvacuous :
    ∃ y : ℤ, ∃ _ : 4 ≤ y, True :=
  ⟨4, by omega, trivial⟩

theorem theorem3_2_b5_unique_vieta_root_nonvacuous :
    ∃ x y z : ℤ, ∃ _ : IsPosOrderedGenMarkov 1 5 x y z,
      ∃ _ : IsVietaRoot 1 (x, y, z), True :=
  ⟨1, 2, 2, isPosOrderedGenMarkov_pos, isVietaRoot_pos, trivial⟩

theorem theorem3_2_b5_all_descend_nonvacuous :
    ∃ x y z : ℤ, ∃ _ : IsPosOrderedGenMarkov 1 5 x y z, True :=
  ⟨1, 2, 2, isPosOrderedGenMarkov_pos, trivial⟩

theorem theorem3_3_a3_infinite_primitive_nonvacuous :
    ∃ n : ℕ, ∃ _ : 1 ≤ n, True :=
  ⟨1, le_refl 1, trivial⟩

theorem theorem3_3_bA3_pos_nonvacuous :
    ∃ n : ℕ, ∃ _ : 1 ≤ n, True :=
  ⟨1, le_refl 1, trivial⟩

/-! ## 4. Conditional-on-Open-Problem Receipts (`L ↔ ¬ FrobeniusMarkovUnicity`) -/

/-- Exact kernel receipt showing that the collision hypothesis of
`markov_collision_vieta_quadratic`, `theorem1_unitary_collision_bounds`, and
`theorem2_2_companion_splits` is satisfiable if and only if Frobenius's Markov
Unicity Conjecture fails. -/
theorem markov_collision_conditional_receipt :
    (∃ x₁ y₁ x₂ y₂ z : ℕ, ∃ _ : IsMarkovTriple x₁ y₁ z, ∃ _ : IsMarkovTriple x₂ y₂ z,
      ∃ _ : (x₁, y₁) ≠ (x₂, y₂), True) ↔ ¬ FrobeniusMarkovUnicity := by
  constructor
  · rintro ⟨x₁, y₁, x₂, y₂, z, h₁, h₂, hne, _⟩ hfrob
    have ⟨hx, hy⟩ := hfrob z x₁ y₁ x₂ y₂ h₁ h₂
    exact hne (Prod.ext hx hy)
  · intro hnot
    by_contra hnone
    apply hnot
    intro z x₁ y₁ x₂ y₂ h₁ h₂
    by_contra hne
    apply hnone
    exact ⟨x₁, y₁, x₂, y₂, z, h₁, h₂,
      fun heq => hne ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩, trivial⟩

end MarkovUnicity.Sanity
