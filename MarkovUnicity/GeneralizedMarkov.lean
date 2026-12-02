/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Int.GCD
public import Mathlib.Logic.Relation
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Tactic

@[expose] public section

namespace MarkovUnicity

/-!
# Generalized Markov Equations (`MarkovUnicity.GeneralizedMarkov`)

Formalizes Theorem 3 of Pod 19 (`markov-unicity`):
1. Exact `D = a^2 * b` rescaling of `x^2 + y^2 + z^2 = a * x * y * z + b` and
   invariance under all three positive coordinate Vieta flips;
2. Theorem 3(1): the `D = 4` toric critical Chebyshev family `v_{n+1} = 3 v_n - v_{n-1}`
   producing `⌊(n - 1) / 2⌋` strictly ordered solutions sharing maximum `v_n` for all
   `n ≥ 5`, plus the single-tree collision `(3, 47, 123)` / `(7, 18, 123) -> (2, 3, 3)`;
3. Theorem 3(2): the `a = 1, b = 4 + m^2` progressing-tree collision family, with
   all-`y` single-root Vieta descent to `(1, 2, 2)` at `m = 1` (`b = 5`);
4. Theorem 3(3): the classical-coefficient `a = 3` infinite primitive collision family
   (`k = 6 n + 1`), the three concrete hyperbolic (`b < 0`) single-tree Vieta descent
   witnesses (`b = -30, -132, -3118494`), and the middle-coordinate Vieta flip bridge
   `(1, 3, 4) -> (1, 1, 4)` at `(a, b) = (1, 14)`.
-/

/-- Generalized Markov Diophantine equation `x^2 + y^2 + z^2 = a * x * y * z + b`. -/
def IsGenMarkov (a b x y z : ℤ) : Prop :=
  x ^ 2 + y ^ 2 + z ^ 2 = a * x * y * z + b

/-- Positive ordered solution `1 ≤ x ≤ y ≤ z` to the generalized Markov equation. -/
def IsPosOrderedGenMarkov (a b x y z : ℤ) : Prop :=
  1 ≤ x ∧ x ≤ y ∧ y ≤ z ∧ IsGenMarkov a b x y z

/-- Strictly ordered positive solution `1 ≤ x < y < z` to the generalized Markov equation. -/
def IsStrictGenMarkov (a b x y z : ℤ) : Prop :=
  1 ≤ x ∧ x < y ∧ y < z ∧ IsGenMarkov a b x y z

/-- Exact `D = a^2 * b` rescaling embedding `(X, Y, Z) = (a x, a y, a z)`. -/
theorem genMarkov_rescale_iff {a : ℤ} (ha : a ≠ 0) (b x y z : ℤ) :
    IsGenMarkov a b x y z ↔ IsGenMarkov 1 (a ^ 2 * b) (a * x) (a * y) (a * z) := by
  unfold IsGenMarkov
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  constructor
  · intro h
    linear_combination a ^ 2 * h
  · intro h
    have hmul : a ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2 - (a * x * y * z + b)) = 0 := by
      linear_combination h
    rcases mul_eq_zero.mp hmul with h0 | hdiff
    · exact absurd h0 ha2
    · linarith

/-- Coordinate-1 Vieta flip invariance. -/
theorem genMarkov_flip_x {a b x y z : ℤ} (h : IsGenMarkov a b x y z) :
    IsGenMarkov a b (a * y * z - x) y z := by
  unfold IsGenMarkov at h ⊢
  linear_combination h

/-- Coordinate-2 Vieta flip invariance. -/
theorem genMarkov_flip_y {a b x y z : ℤ} (h : IsGenMarkov a b x y z) :
    IsGenMarkov a b x (a * x * z - y) z := by
  unfold IsGenMarkov at h ⊢
  linear_combination h

/-- Coordinate-3 Vieta flip invariance. -/
theorem genMarkov_flip_z {a b x y z : ℤ} (h : IsGenMarkov a b x y z) :
    IsGenMarkov a b x y (a * x * y - z) := by
  unfold IsGenMarkov at h ⊢
  linear_combination h

/-- Sort three integers into nondecreasing order `(min, mid, max)`. -/
def sortTriple (u v w : ℤ) : ℤ × ℤ × ℤ :=
  let lo := min u (min v w)
  let hi := max u (max v w)
  (lo, u + v + w - lo - hi, hi)

theorem sortTriple_ordered (u v w : ℤ) :
    let t := sortTriple u v w
    t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 := by
  unfold sortTriple
  rcases le_total u v with huv | hvu <;> rcases le_total v w with hvw | hwv <;>
    rcases le_total u w with huw | hwu <;> simp only [min_def, max_def] <;>
    split_ifs <;> omega

theorem sortTriple_sum (u v w : ℤ) :
    let t := sortTriple u v w
    t.1 + t.2.1 + t.2.2 = u + v + w := by
  unfold sortTriple
  dsimp
  ring

theorem sortTriple_pos {u v w : ℤ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hw : 1 ≤ w) :
    1 ≤ (sortTriple u v w).1 := by
  unfold sortTriple
  exact le_min hu (le_min hv hw)

theorem sortTriple_genMarkov {a b u v w : ℤ} (h : IsGenMarkov a b u v w) :
    let t := sortTriple u v w
    IsGenMarkov a b t.1 t.2.1 t.2.2 := by
  unfold IsGenMarkov at h ⊢
  unfold sortTriple
  rcases le_total u v with huv | hvu <;> rcases le_total v w with hvw | hwv <;>
    rcases le_total u w with huw | hwu <;> simp only [min_def, max_def] <;>
    split_ifs <;> first | linear_combination h | omega

theorem sortTriple_of_le {u v w : ℤ} (h1 : u ≤ v) (h2 : v ≤ w) :
    sortTriple u v w = (u, v, w) := by
  unfold sortTriple
  simp only [min_def, max_def]
  split_ifs <;> ext <;> dsimp <;> omega

theorem sortTriple_rot_right {u v w : ℤ} (h1 : w ≤ u) (h2 : u ≤ v) :
    sortTriple u v w = (w, u, v) := by
  unfold sortTriple
  simp only [min_def, max_def]
  split_ifs <;> ext <;> dsimp <;> omega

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

theorem vietaDescendStep_preserves {a b : ℤ} {t₁ t₂ : ℤ × ℤ × ℤ}
    (h₁ : IsPosOrderedGenMarkov a b t₁.1 t₁.2.1 t₁.2.2) (hstep : VietaDescendStep a t₁ t₂) :
    IsPosOrderedGenMarkov a b t₂.1 t₂.2.1 t₂.2.2 := by
  rcases t₁ with ⟨x, y, z⟩
  rcases h₁ with ⟨hx, hxy, hyz, hgm⟩
  dsimp at hx hxy hyz hgm
  rcases hstep.1 with ⟨hpos, rfl⟩ | ⟨hpos, rfl⟩ | ⟨hpos, rfl⟩
  · have ⟨ho1, ho2⟩ := sortTriple_ordered (a * y * z - x) y z
    exact ⟨sortTriple_pos hpos (by omega) (by omega), ho1, ho2,
      sortTriple_genMarkov (genMarkov_flip_x hgm)⟩
  · have ⟨ho1, ho2⟩ := sortTriple_ordered x (a * x * z - y) z
    exact ⟨sortTriple_pos hx hpos (by omega), ho1, ho2,
      sortTriple_genMarkov (genMarkov_flip_y hgm)⟩
  · have ⟨ho1, ho2⟩ := sortTriple_ordered x y (a * x * y - z)
    exact ⟨sortTriple_pos hx (by omega) hpos, ho1, ho2,
      sortTriple_genMarkov (genMarkov_flip_z hgm)⟩

theorem vietaDescends_preserves {a b : ℤ} {t₁ t₂ : ℤ × ℤ × ℤ}
    (h₁ : IsPosOrderedGenMarkov a b t₁.1 t₁.2.1 t₁.2.2) (hdesc : VietaDescends a t₁ t₂) :
    IsPosOrderedGenMarkov a b t₂.1 t₂.2.1 t₂.2.2 := by
  induction hdesc with
  | refl => exact h₁
  | tail _ hstep ih => exact vietaDescendStep_preserves ih hstep

private theorem isVietaRoot_of_bounds {a x y z : ℤ}
    (h1 : a * y * z - x < 1 ∨ x ≤ a * y * z - x)
    (h2 : a * x * z - y < 1 ∨ y ≤ a * x * z - y)
    (h3 : a * x * y - z < 1 ∨ z ≤ a * x * y - z) :
    IsVietaRoot a (x, y, z) := by
  intro t' ⟨hflip, hsum⟩
  rcases hflip with ⟨hpos, rfl⟩ | ⟨hpos, rfl⟩ | ⟨hpos, rfl⟩
  · have hs := sortTriple_sum (a * y * z - x) y z
    dsimp at hs hsum
    omega
  · have hs := sortTriple_sum x (a * x * z - y) z
    dsimp at hs hsum
    omega
  · have hs := sortTriple_sum x y (a * x * y - z)
    dsimp at hs hsum
    omega

/-! ## Theorem 3(1): `D = 4` Toric Critical Chebyshev Family -/

/-- Chebyshev–Lucas sequence `v_0 = 2, v_1 = 3, v_{n+2} = 3 v_{n+1} - v_n`. -/
def chebV : ℕ → ℤ
  | 0 => 2
  | 1 => 3
  | n + 2 => 3 * chebV (n + 1) - chebV n

theorem chebV_ge_two_and_lt_succ (n : ℕ) :
    2 ≤ chebV n ∧ chebV n < chebV (n + 1) := by
  induction n with
  | zero => simp [chebV]
  | succ k ih =>
    rcases ih with ⟨h2, hlt⟩
    refine ⟨by omega, ?_⟩
    simp only [chebV]
    omega

theorem chebV_strictMono : StrictMono chebV :=
  strictMono_nat_of_lt_succ (fun n => (chebV_ge_two_and_lt_succ n).2)

/-- Product-to-sum identity `v_a * v_{a + d} = v_{2a + d} + v_d`. -/
theorem chebV_mul (a d : ℕ) :
    chebV a * chebV (a + d) = chebV (2 * a + d) + chebV d := by
  induction a using Nat.strong_induction_on generalizing d with
  | h a ih =>
    match a with
    | 0 =>
      simp [chebV]
      ring
    | 1 =>
      have hrec : chebV (d + 2) = 3 * chebV (d + 1) - chebV d := rfl
      have h1 : 1 + d = d + 1 := by omega
      have h2 : 2 * 1 + d = d + 2 := by omega
      rw [h1, h2]
      simp only [chebV] at hrec ⊢
      linarith
    | k + 2 =>
      have hrec_a : chebV (k + 2) = 3 * chebV (k + 1) - chebV k := rfl
      have ih1 := ih (k + 1) (by omega) (d + 1)
      have ih0 := ih k (by omega) (d + 2)
      have heq1 : k + 1 + (d + 1) = k + 2 + d := by omega
      have heq2 : k + (d + 2) = k + 2 + d := by omega
      have heq3 : 2 * (k + 1) + (d + 1) = 2 * k + d + 3 := by omega
      have heq4 : 2 * k + (d + 2) = 2 * k + d + 2 := by omega
      have heq5 : 2 * (k + 2) + d = 2 * k + d + 4 := by omega
      rw [heq1, heq3] at ih1
      rw [heq2, heq4] at ih0
      have hstep1 : chebV (2 * k + d + 4) = 3 * chebV (2 * k + d + 3) - chebV (2 * k + d + 2) := rfl
      have hstep2 : chebV (d + 2) = 3 * chebV (d + 1) - chebV d := rfl
      rw [hrec_a, heq5]
      linarith

/-- Every triple `(v_j, v_m, v_{j + m})` solves `x^2 + y^2 + z^2 = x * y * z + 4`. -/
theorem chebV_genMarkov (j m : ℕ) :
    IsGenMarkov 1 4 (chebV j) (chebV m) (chebV (j + m)) := by
  suffices aux : ∀ a b : ℕ, a ≤ b → IsGenMarkov 1 4 (chebV a) (chebV b) (chebV (a + b)) by
    rcases le_total j m with hle | hle
    · exact aux j m hle
    · have h := aux m j hle
      unfold IsGenMarkov at h ⊢
      rw [Nat.add_comm] at h
      linarith
  intro a b hab
  unfold IsGenMarkov
  set d := b - a
  have hb : b = a + d := by omega
  have h1 := chebV_mul a d
  have h2 := chebV_mul a 0
  have h3 := chebV_mul b 0
  have h4 := chebV_mul (a + b) 0
  have h5 := chebV_mul d (2 * a)
  rw [← hb] at h1
  have h5a : d + 2 * a = a + b := by omega
  have h5b : 2 * d + 2 * a = 2 * b := by omega
  rw [h5a, h5b] at h5
  have hv0 : chebV 0 = 2 := rfl
  simp only [Nat.add_zero, hv0] at h2 h3 h4
  have h2a : 2 * a + d = a + b := by omega
  rw [h2a] at h1
  linear_combination h2 + h3 - chebV (a + b) * h1 - h5

/-- **Theorem 3(1) (Strict Ordering):** For `1 ≤ j` and `2 * j < n`,
`(v_j, v_{n - j}, v_n)` is a strictly ordered positive solution of
`x^2 + y^2 + z^2 = x * y * z + 4`. -/
theorem theorem3_1_chebyshev_strict {n j : ℕ} (hj1 : 1 ≤ j) (hj2 : 2 * j < n) :
    IsStrictGenMarkov 1 4 (chebV j) (chebV (n - j)) (chebV n) := by
  have hge := (chebV_ge_two_and_lt_succ j).1
  have hlt1 : chebV j < chebV (n - j) := chebV_strictMono (by omega)
  have hlt2 : chebV (n - j) < chebV n := chebV_strictMono (by omega)
  have hgm := chebV_genMarkov j (n - j)
  rw [Nat.add_sub_of_le (by omega)] at hgm
  exact ⟨by omega, hlt1, hlt2, hgm⟩

/-- **Theorem 3(1) (Exact Multiplicity `⌊(n - 1) / 2⌋`):** For every `n ≥ 5`, `z = chebV n`
is the maximum of `(n - 1) / 2` distinct strictly ordered solutions to
`x^2 + y^2 + z^2 = x * y * z + 4`. -/
theorem theorem3_1_chebyshev_multiplicity {n : ℕ} (hn : 5 ≤ n) :
    let sols := (Finset.Icc 1 ((n - 1) / 2)).image (fun j => (chebV j, chebV (n - j), chebV n))
    sols.card = (n - 1) / 2 ∧
    (∀ t ∈ sols, t.2.2 = chebV n ∧ IsStrictGenMarkov 1 4 t.1 t.2.1 t.2.2) := by
  intro sols
  have hinj : Set.InjOn (fun j : ℕ => (chebV j, chebV (n - j), chebV n))
      (Finset.Icc 1 ((n - 1) / 2)) := by
    intro j₁ _ j₂ _ heq
    have h1 : chebV j₁ = chebV j₂ := congrArg Prod.fst heq
    exact chebV_strictMono.injective h1
  refine ⟨?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
    omega
  · intro t ht
    rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩
    rw [Finset.mem_Icc] at hj
    exact ⟨rfl, theorem3_1_chebyshev_strict hj.1 (by omega)⟩

/-- **Theorem 3(1) (Single-Tree Collision at `z = 123`):** `(3, 47, 123)` and `(7, 18, 123)`
are distinct strictly ordered solutions of `x^2 + y^2 + z^2 = x * y * z + 4` both descending
via positive coordinate Vieta flips to the Vieta root `(2, 3, 3)`. -/
theorem theorem3_1_single_tree_123 :
    chebV 5 = 123 ∧
    IsStrictGenMarkov 1 4 3 47 123 ∧
    IsStrictGenMarkov 1 4 7 18 123 ∧
    ((3 : ℤ), (47 : ℤ), (123 : ℤ)) ≠ (7, 18, 123) ∧
    VietaDescends 1 (3, 47, 123) (2, 3, 3) ∧
    VietaDescends 1 (7, 18, 123) (2, 3, 3) ∧
    IsVietaRoot 1 (2, 3, 3) := by
  have step_3_47_123 : VietaDescendStep 1 (3, 47, 123) (3, 18, 47) :=
    ⟨Or.inr (Or.inr ⟨by norm_num, by decide⟩), by norm_num⟩
  have step_3_18_47 : VietaDescendStep 1 (3, 18, 47) (3, 7, 18) :=
    ⟨Or.inr (Or.inr ⟨by norm_num, by decide⟩), by norm_num⟩
  have step_3_7_18 : VietaDescendStep 1 (3, 7, 18) (3, 3, 7) :=
    ⟨Or.inr (Or.inr ⟨by norm_num, by decide⟩), by norm_num⟩
  have step_3_3_7 : VietaDescendStep 1 (3, 3, 7) (2, 3, 3) :=
    ⟨Or.inr (Or.inr ⟨by norm_num, by decide⟩), by norm_num⟩
  have step_7_18_123 : VietaDescendStep 1 (7, 18, 123) (3, 7, 18) :=
    ⟨Or.inr (Or.inr ⟨by norm_num, by decide⟩), by norm_num⟩
  have d_3_7_18 : VietaDescends 1 (3, 7, 18) (2, 3, 3) :=
    Relation.ReflTransGen.head step_3_7_18 (Relation.ReflTransGen.single step_3_3_7)
  refine ⟨by decide, ⟨by norm_num, by norm_num, by norm_num, by unfold IsGenMarkov; norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by unfold IsGenMarkov; norm_num⟩, by decide,
    Relation.ReflTransGen.head step_3_47_123 (Relation.ReflTransGen.head step_3_18_47 d_3_7_18),
    Relation.ReflTransGen.head step_7_18_123 d_3_7_18,
    isVietaRoot_of_bounds (Or.inr (by norm_num)) (Or.inr (by norm_num)) (Or.inr (by norm_num))⟩

/-! ## Theorem 3(2): `a = 1, b = 4 + m^2` Progressing-Tree Family & `b = 5` Single Root -/

/-- **Theorem 3(2) (Parametric Family):** For every `m ≥ 1` and `y ≥ m + 3`,
`z = y * (y + m) - 2` is shared by two distinct strictly ordered solutions
`(2, z - m, z)` and `(y, y + m, z)` of `x^2 + y^2 + z^2 = x * y * z + (4 + m^2)`. -/
theorem theorem3_2_parabolic_family {m y : ℤ} (hm : 1 ≤ m) (hy : m + 3 ≤ y) :
    let z := y * (y + m) - 2
    IsStrictGenMarkov 1 (4 + m ^ 2) 2 (z - m) z ∧
    IsStrictGenMarkov 1 (4 + m ^ 2) y (y + m) z ∧
    ((2 : ℤ), z - m, z) ≠ (y, y + m, z) := by
  intro z
  refine ⟨⟨by omega, by nlinarith, by omega, by unfold IsGenMarkov; ring⟩,
          ⟨by omega, by omega, by nlinarith, by unfold IsGenMarkov; ring⟩, ?_⟩
  intro heq
  have h2y : (2 : ℤ) = y := congrArg Prod.fst heq
  omega

private theorem b5_spine_descends (k : ℕ) :
    VietaDescends 1 (2, (2 : ℤ) + k, (3 : ℤ) + k) (1, 2, 2) := by
  induction k with
  | zero =>
    have hstep : VietaDescendStep 1 (2, 2, 3) (1, 2, 2) :=
      ⟨Or.inr (Or.inr ⟨by norm_num, by decide⟩), by norm_num⟩
    have hsingle : VietaDescends 1 (2, 2, 3) (1, 2, 2) := Relation.ReflTransGen.single hstep
    simpa using hsingle
  | succ k ih =>
    have hstep : VietaDescendStep 1 (2, (2 : ℤ) + (k + 1 : ℕ), (3 : ℤ) + (k + 1 : ℕ))
        (2, (2 : ℤ) + k, (3 : ℤ) + k) := by
      refine ⟨Or.inr (Or.inr ⟨by omega, ?_⟩), by dsimp; omega⟩
      have hflip : 1 * 2 * ((2 : ℤ) + (k + 1 : ℕ)) - ((3 : ℤ) + (k + 1 : ℕ)) = (2 : ℤ) + k := by
        push_cast; ring
      rw [hflip]
      have hsort : sortTriple 2 ((2 : ℤ) + (k + 1 : ℕ)) ((2 : ℤ) + k) =
          (2, (2 : ℤ) + k, (2 : ℤ) + (k + 1 : ℕ)) := by
        unfold sortTriple
        simp only [min_def, max_def]
        split_ifs <;> ext <;> dsimp <;> omega
      rw [hsort]
      refine Prod.ext rfl (Prod.ext rfl (by push_cast; omega))
    exact Relation.ReflTransGen.head hstep ih

/-- **Theorem 3(2) (`b = 5` Single-Root Descent):** At `m = 1` (`b = 5`), for every `y ≥ 4`,
both strictly ordered colliding triples `(2, z - 1, z)` and `(y, y + 1, z)` with
`z = y * (y + 1) - 2` descend via positive coordinate Vieta flips to the Vieta root `(1, 2, 2)`. -/
theorem theorem3_2_b5_single_root {y : ℤ} (hy : 4 ≤ y) :
    let z := y * (y + 1) - 2
    IsStrictGenMarkov 1 5 2 (z - 1) z ∧
    IsStrictGenMarkov 1 5 y (y + 1) z ∧
    ((2 : ℤ), z - 1, z) ≠ (y, y + 1, z) ∧
    VietaDescends 1 (2, z - 1, z) (1, 2, 2) ∧
    VietaDescends 1 (y, y + 1, z) (1, 2, 2) ∧
    IsVietaRoot 1 (1, 2, 2) := by
  intro z
  have ⟨hA, hB, hne⟩ := theorem3_2_parabolic_family (m := 1) (y := y) (by omega) (by omega)
  have h5 : (4 : ℤ) + 1 ^ 2 = 5 := by norm_num
  rw [h5] at hA hB
  have hzge : 3 ≤ z := by nlinarith
  have hdA : VietaDescends 1 (2, z - 1, z) (1, 2, 2) := by
    set k : ℕ := Int.toNat (z - 3)
    have hk : (k : ℤ) = z - 3 := Int.toNat_of_nonneg (by omega)
    have hsp := b5_spine_descends k
    have heq1 : (2 : ℤ) + k = z - 1 := by omega
    have heq2 : (3 : ℤ) + k = z := by omega
    rwa [heq1, heq2] at hsp
  have hstepB : VietaDescendStep 1 (y, y + 1, z) (2, y, y + 1) := by
    refine ⟨Or.inr (Or.inr ⟨by nlinarith, ?_⟩), by dsimp; nlinarith⟩
    have hflip : 1 * y * (y + 1) - z = 2 := by dsimp [z]; ring
    rw [hflip]
    exact (sortTriple_rot_right (by omega) (by omega)).symm
  have hdB : VietaDescends 1 (y, y + 1, z) (1, 2, 2) := by
    refine Relation.ReflTransGen.head hstepB ?_
    set k : ℕ := Int.toNat (y - 2)
    have hk : (k : ℤ) = y - 2 := Int.toNat_of_nonneg (by omega)
    have hsp := b5_spine_descends k
    have heq1 : (2 : ℤ) + k = y := by omega
    have heq2 : (3 : ℤ) + k = y + 1 := by omega
    rwa [heq1, heq2] at hsp
  refine ⟨hA, hB, hne, hdA, hdB,
    isVietaRoot_of_bounds (Or.inr (by norm_num)) (Or.inl (by norm_num)) (Or.inl (by norm_num))⟩

/-- **Theorem 3(2) (Global Uniqueness of the `b = 5` Vieta Root):** `(1, 2, 2)` is the
unique positive ordered Vieta root of `x^2 + y^2 + z^2 = x * y * z + 5`. -/
theorem theorem3_2_b5_unique_vieta_root {x y z : ℤ}
    (h : IsPosOrderedGenMarkov 1 5 x y z) (hroot : IsVietaRoot 1 (x, y, z)) :
    x = 1 ∧ y = 2 ∧ z = 2 := by
  rcases h with ⟨hx, hxy, hyz, hgm⟩
  unfold IsGenMarkov at hgm
  by_cases hx1 : x = 1
  · subst hx1
    have h4 : (2 * z - y) ^ 2 + 3 * y ^ 2 = 16 := by linarith
    have hy2 : y ≤ 2 := by nlinarith
    have hy12 : y = 1 ∨ y = 2 := by omega
    rcases hy12 with rfl | rfl
    · have hsq : (2 * z - 1) ^ 2 = 13 := by linarith
      have : 2 * z - 1 ≤ 3 ∨ 4 ≤ 2 * z - 1 := by omega
      rcases this with hle | hge
      · have : 0 ≤ 2 * z - 1 := by omega
        nlinarith
      · nlinarith
    · have hfac : z * (z - 2) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h0 | h2
      · omega
      · exact ⟨rfl, rfl, by omega⟩
  · by_cases hx2 : x = 2
    · subst hx2
      exfalso
      have hsq : (z - y) ^ 2 = 1 := by linarith
      have hzy : z = y + 1 := by nlinarith
      have hstep : VietaDescendStep 1 (2, y, z) (sortTriple 2 y (1 * 2 * y - z)) := by
        refine ⟨Or.inr (Or.inr ⟨by omega, rfl⟩), ?_⟩
        rw [sortTriple_sum]
        dsimp
        omega
      exact hroot _ hstep
    · exfalso
      have hx3 : 3 ≤ x := by omega
      set z' := 1 * x * y - z
      have hzz' : z * z' = x ^ 2 + y ^ 2 - 5 := by dsimp [z']; linarith
      have hz'pos : 1 ≤ z' := by
        have h13 : 13 ≤ z * z' := by nlinarith
        have hzpos : 0 < z := by omega
        by_contra hlt
        have : z' ≤ 0 := by omega
        have : z * z' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hzpos) this
        linarith
      have hquad : (y - z) * (y - z') = x ^ 2 + (2 - x) * y ^ 2 - 5 := by
        dsimp [z']; linarith
      have hneg : x ^ 2 + (2 - x) * y ^ 2 - 5 < 0 := by
        have hle2 : 2 - x ≤ -1 := by omega
        have hmul : (2 - x) * y ^ 2 ≤ (-1) * y ^ 2 :=
          mul_le_mul_of_nonneg_right hle2 (sq_nonneg y)
        have hxy2 : x ^ 2 ≤ y ^ 2 := by nlinarith
        linarith
      have hz'lt : z' < z := by
        by_contra hge
        have hyz' : y - z' ≤ 0 := by omega
        have hyz0 : y - z ≤ 0 := by omega
        have hnn : 0 ≤ (y - z) * (y - z') := mul_nonneg_of_nonpos_of_nonpos hyz0 hyz'
        linarith
      have hstep : VietaDescendStep 1 (x, y, z) (sortTriple x y z') := by
        refine ⟨Or.inr (Or.inr ⟨hz'pos, rfl⟩), ?_⟩
        rw [sortTriple_sum]
        dsimp
        omega
      exact hroot _ hstep

/-- **Theorem 3(2) (Universal `b = 5` Descent):** Every positive ordered solution `(x, y, z)`
to `x^2 + y^2 + z^2 = x * y * z + 5` descends via positive coordinate Vieta flips to the
unique global Vieta root `(1, 2, 2)`. -/
theorem theorem3_2_b5_all_descend {x y z : ℤ}
    (h : IsPosOrderedGenMarkov 1 5 x y z) :
    VietaDescends 1 (x, y, z) (1, 2, 2) := by
  suffices hall : ∀ s : ℕ, ∀ a b c : ℤ,
      IsPosOrderedGenMarkov 1 5 a b c → Int.toNat (a + b + c) = s →
      VietaDescends 1 (a, b, c) (1, 2, 2) from
    hall (Int.toNat (x + y + z)) x y z h rfl
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro a b c hab hs
    by_cases hroot : IsVietaRoot 1 (a, b, c)
    · have ⟨ha, hb, hc⟩ := theorem3_2_b5_unique_vieta_root hab hroot
      rw [ha, hb, hc]
      exact Relation.ReflTransGen.refl
    · unfold IsVietaRoot at hroot
      push Not at hroot
      rcases hroot with ⟨⟨a', b', c'⟩, hstep⟩
      have ht' : IsPosOrderedGenMarkov 1 5 a' b' c' :=
        vietaDescendStep_preserves hab hstep
      have hsum_pos : 0 ≤ a' + b' + c' := by
        have := ht'.1; have := ht'.2.1; have := ht'.2.2.1; omega
      have hab_pos : 0 ≤ a + b + c := by
        have := hab.1; have := hab.2.1; have := hab.2.2.1; omega
      have h1 : (Int.toNat (a' + b' + c') : ℤ) = a' + b' + c' :=
        Int.toNat_of_nonneg hsum_pos
      have h2 : (Int.toNat (a + b + c) : ℤ) = a + b + c :=
        Int.toNat_of_nonneg hab_pos
      rw [hs] at h2
      have hsum_lt : a' + b' + c' < a + b + c := hstep.2
      have hlt : Int.toNat (a' + b' + c') < s := by omega
      exact Relation.ReflTransGen.head hstep (ih (Int.toNat (a' + b' + c')) hlt a' b' c' ht' rfl)

/-! ## Theorem 3(3): Classical `a = 3` Infinite Primitive Family & Hyperbolic Witnesses -/

/-- Exact integer maximum `z_k = (k^4 + 2 k^3 + 3 k^2 + 2 k + 4) / 6` for `k = 6 n + 1`. -/
def zA3 (n : ℕ) : ℤ :=
  216 * (n : ℤ) ^ 4 + 216 * (n : ℤ) ^ 3 + 90 * (n : ℤ) ^ 2 + 18 * (n : ℤ) + 2

/-- Common constant `b_k` shared by `(1, k^2 + k + 2, z_k)` and `(k, k + 1, z_k)` at `a = 3`. -/
def bA3 (n : ℕ) : ℤ :=
  let k : ℤ := 6 * (n : ℤ) + 1
  1 + (k ^ 2 + k + 2) ^ 2 + (zA3 n) ^ 2 - 3 * 1 * (k ^ 2 + k + 2) * (zA3 n)

theorem zA3_six_mul (n : ℕ) :
    let k : ℤ := 6 * (n : ℤ) + 1
    6 * zA3 n = k ^ 4 + 2 * k ^ 3 + 3 * k ^ 2 + 2 * k + 4 := by
  dsimp [zA3]
  ring

/-- **Theorem 3(3) (Infinite Primitive `a = 3` Family):** For every `n ≥ 1` (`k = 6 n + 1`),
`zA3 n` is shared by two distinct primitive (`gcd = 1`) strictly ordered solutions
`(1, k^2 + k + 2, zA3 n)` and `(k, k + 1, zA3 n)` of `x^2 + y^2 + z^2 = 3 * x * y * z + bA3 n`. -/
theorem theorem3_3_a3_infinite_primitive {n : ℕ} (hn : 1 ≤ n) :
    let k : ℤ := 6 * (n : ℤ) + 1
    IsStrictGenMarkov 3 (bA3 n) 1 (k ^ 2 + k + 2) (zA3 n) ∧
    IsStrictGenMarkov 3 (bA3 n) k (k + 1) (zA3 n) ∧
    ((1 : ℤ), k ^ 2 + k + 2, zA3 n) ≠ (k, k + 1, zA3 n) ∧
    Int.gcd (Int.gcd 1 (k ^ 2 + k + 2)) (zA3 n) = 1 ∧
    Int.gcd (Int.gcd k (k + 1)) (zA3 n) = 1 := by
  intro k
  have hnZ : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hk7 : 7 ≤ k := by dsimp [k]; omega
  have hsix := zA3_six_mul n
  have hz_gt : k ^ 2 + k + 2 < zA3 n := by
    have hk2 : 49 ≤ k ^ 2 := by nlinarith
    have hk3 : 343 ≤ k ^ 3 := by nlinarith
    have hk4 : 2401 ≤ k ^ 4 := by nlinarith
    nlinarith
  have hgm1 : IsGenMarkov 3 (bA3 n) 1 (k ^ 2 + k + 2) (zA3 n) := by
    unfold IsGenMarkov bA3
    dsimp [k]
    ring
  have hgm2 : IsGenMarkov 3 (bA3 n) k (k + 1) (zA3 n) := by
    unfold IsGenMarkov bA3
    have h6 : 6 * zA3 n = k ^ 4 + 2 * k ^ 3 + 3 * k ^ 2 + 2 * k + 4 := hsix
    dsimp [k] at h6 ⊢
    linarith
  have hgcd1 : Int.gcd (Int.gcd 1 (k ^ 2 + k + 2)) (zA3 n) = 1 := by
    have h1 : Int.gcd 1 (k ^ 2 + k + 2) = 1 := by simp
    rw [h1]
    simp
  have hgcd2 : Int.gcd (Int.gcd k (k + 1)) (zA3 n) = 1 := by
    have hkk : Int.gcd k (k + 1) = 1 := by
      have : (k : ℤ).natAbs = 6 * n + 1 := by
        dsimp [k]
        omega
      have h2 : (k + 1 : ℤ).natAbs = 6 * n + 2 := by
        dsimp [k]
        omega
      rw [Int.gcd, this, h2]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    rw [hkk]
    simp
  refine ⟨⟨by omega, by nlinarith, hz_gt, hgm1⟩,
          ⟨by omega, by omega, by nlinarith, hgm2⟩, ?_, hgcd1, hgcd2⟩
  intro heq
  have : (1 : ℤ) = k := congrArg Prod.fst heq
  omega

/-- **Theorem 3(3) (Positivity of `bA3 n`):** For every `n ≥ 1`, `bA3 n > 0`
(in particular `bA3 n ≠ 0`, establishing a genuine non-classical `a = 3, b ≠ 0` family). -/
theorem theorem3_3_bA3_pos {n : ℕ} (hn : 1 ≤ n) : 0 < bA3 n := by
  have hnZ : (1 : ℤ) ≤ n := by exact_mod_cast hn
  set t : ℤ := (n : ℤ) - 1
  have ht : (0 : ℤ) ≤ t := by omega
  have hnt : (n : ℤ) = t + 1 := by omega
  have hpoly :
      bA3 n =
        46656 * t ^ 8 + 466560 * t ^ 7 + 2021760 * t ^ 6 + 4957200 * t ^ 5 +
          7517340 * t ^ 4 + 7211700 * t ^ 3 + 4267080 * t ^ 2 + 1420200 * t + 202821 := by
    have hdef :
        bA3 n =
          1 + ((6 * (n : ℤ) + 1) ^ 2 + (6 * (n : ℤ) + 1) + 2) ^ 2 + (zA3 n) ^ 2 -
            3 * 1 * ((6 * (n : ℤ) + 1) ^ 2 + (6 * (n : ℤ) + 1) + 2) * (zA3 n) := rfl
    rw [hdef]
    unfold zA3
    rw [hnt]
    ring
  rw [hpoly]
  have h2 : 0 ≤ t ^ 2 := pow_nonneg ht 2
  have h3 : 0 ≤ t ^ 3 := pow_nonneg ht 3
  have h4 : 0 ≤ t ^ 4 := pow_nonneg ht 4
  have h5 : 0 ≤ t ^ 5 := pow_nonneg ht 5
  have h6 : 0 ≤ t ^ 6 := pow_nonneg ht 6
  have h7 : 0 ≤ t ^ 7 := pow_nonneg ht 7
  have h8 : 0 ≤ t ^ 8 := pow_nonneg ht 8
  linarith

/-- **Theorem 3(3) (Hyperbolic Single-Tree Witness `a = 3, b = -30`):**
`(1, 128, 335)` and `(7, 16, 335)` both satisfy `IsStrictGenMarkov 3 (-30)` and descend
via positive coordinate Vieta flips to the Vieta root `(1, 5, 7)`. -/
theorem theorem3_3_hyperbolic_b_neg30 :
    IsStrictGenMarkov 3 (-30) 1 128 335 ∧
    IsStrictGenMarkov 3 (-30) 7 16 335 ∧
    ((1 : ℤ), (128 : ℤ), (335 : ℤ)) ≠ (7, 16, 335) ∧
    VietaDescends 3 (1, 128, 335) (1, 5, 7) ∧
    VietaDescends 3 (7, 16, 335) (1, 5, 7) ∧
    IsVietaRoot 3 (1, 5, 7) := by
  have s1 : VietaDescendStep 3 (1, 128, 335) (1, 49, 128) :=
    ⟨Or.inr (Or.inr ⟨by norm_num, by decide⟩), by norm_num⟩
  have s2 : VietaDescendStep 3 (1, 49, 128) (1, 19, 49) :=
    ⟨Or.inr (Or.inr ⟨by norm_num, by decide⟩), by norm_num⟩
  have s3 : VietaDescendStep 3 (1, 19, 49) (1, 8, 19) :=
    ⟨Or.inr (Or.inr ⟨by norm_num, by decide⟩), by norm_num⟩
  have s4 : VietaDescendStep 3 (1, 8, 19) (1, 5, 8) :=
    ⟨Or.inr (Or.inr ⟨by norm_num, by decide⟩), by norm_num⟩
  have s5 : VietaDescendStep 3 (1, 5, 8) (1, 5, 7) :=
    ⟨Or.inr (Or.inr ⟨by norm_num, by decide⟩), by norm_num⟩
  have t1 : VietaDescendStep 3 (7, 16, 335) (1, 7, 16) :=
    ⟨Or.inr (Or.inr ⟨by norm_num, by decide⟩), by norm_num⟩
  have t2 : VietaDescendStep 3 (1, 7, 16) (1, 5, 7) :=
    ⟨Or.inr (Or.inr ⟨by norm_num, by decide⟩), by norm_num⟩
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by unfold IsGenMarkov; norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by unfold IsGenMarkov; norm_num⟩, by decide,
    Relation.ReflTransGen.head s1 (Relation.ReflTransGen.head s2
      (Relation.ReflTransGen.head s3 (Relation.ReflTransGen.head s4
        (Relation.ReflTransGen.single s5)))),
    Relation.ReflTransGen.head t1 (Relation.ReflTransGen.single t2),
    isVietaRoot_of_bounds (Or.inr (by norm_num)) (Or.inr (by norm_num)) (Or.inr (by norm_num))⟩

/-- **Theorem 3(3) (Hyperbolic Single-Tree Witness `a = 3, b = -132`):**
`(2, 133, 775)` and `(7, 37, 775)` both satisfy `IsStrictGenMarkov 3 (-132)` and descend
via positive coordinate Vieta flips to the Vieta root `(2, 5, 7)`. -/
theorem theorem3_3_hyperbolic_b_neg132 :
    IsStrictGenMarkov 3 (-132) 2 133 775 ∧
    IsStrictGenMarkov 3 (-132) 7 37 775 ∧
    ((2 : ℤ), (133 : ℤ), (775 : ℤ)) ≠ (7, 37, 775) ∧
    VietaDescends 3 (2, 133, 775) (2, 5, 7) ∧
    VietaDescends 3 (7, 37, 775) (2, 5, 7) ∧
    IsVietaRoot 3 (2, 5, 7) := by
  have s1 : VietaDescendStep 3 (2, 133, 775) (2, 23, 133) :=
    ⟨Or.inr (Or.inr ⟨by norm_num, by decide⟩), by norm_num⟩
  have s2 : VietaDescendStep 3 (2, 23, 133) (2, 5, 23) :=
    ⟨Or.inr (Or.inr ⟨by norm_num, by decide⟩), by norm_num⟩
  have s3 : VietaDescendStep 3 (2, 5, 23) (2, 5, 7) :=
    ⟨Or.inr (Or.inr ⟨by norm_num, by decide⟩), by norm_num⟩
  have t1 : VietaDescendStep 3 (7, 37, 775) (2, 7, 37) :=
    ⟨Or.inr (Or.inr ⟨by norm_num, by decide⟩), by norm_num⟩
  have t2 : VietaDescendStep 3 (2, 7, 37) (2, 5, 7) :=
    ⟨Or.inr (Or.inr ⟨by norm_num, by decide⟩), by norm_num⟩
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by unfold IsGenMarkov; norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by unfold IsGenMarkov; norm_num⟩, by decide,
    Relation.ReflTransGen.head s1 (Relation.ReflTransGen.head s2 (Relation.ReflTransGen.single s3)),
    Relation.ReflTransGen.head t1 (Relation.ReflTransGen.single t2),
    isVietaRoot_of_bounds (Or.inr (by norm_num)) (Or.inr (by norm_num)) (Or.inr (by norm_num))⟩

/-- **Theorem 3(3) (Hyperbolic Single-Tree Witness `a = 3, b = -3,118,494`):**
`(331, 10619, 10544656)` and `(11, 319829, 10544656)` both satisfy
`IsStrictGenMarkov 3 (-3118494)` and descend via positive coordinate Vieta flips to the
Vieta root `(11, 304, 331)`. -/
theorem theorem3_3_hyperbolic_b_neg3118494 :
    IsStrictGenMarkov 3 (-3118494) 331 10619 10544656 ∧
    IsStrictGenMarkov 3 (-3118494) 11 319829 10544656 ∧
    ((331 : ℤ), (10619 : ℤ), (10544656 : ℤ)) ≠ (11, 319829, 10544656) ∧
    VietaDescends 3 (331, 10619, 10544656) (11, 304, 331) ∧
    VietaDescends 3 (11, 319829, 10544656) (11, 304, 331) ∧
    IsVietaRoot 3 (11, 304, 331) := by
  have s1 : VietaDescendStep 3 (331, 10619, 10544656) (11, 331, 10619) :=
    ⟨Or.inr (Or.inr ⟨by norm_num, by decide⟩), by norm_num⟩
  have s2 : VietaDescendStep 3 (11, 331, 10619) (11, 304, 331) :=
    ⟨Or.inr (Or.inr ⟨by norm_num, by decide⟩), by norm_num⟩
  have t1 : VietaDescendStep 3 (11, 319829, 10544656) (11, 9701, 319829) :=
    ⟨Or.inr (Or.inr ⟨by norm_num, by decide⟩), by norm_num⟩
  have t2 : VietaDescendStep 3 (11, 9701, 319829) (11, 304, 9701) :=
    ⟨Or.inr (Or.inr ⟨by norm_num, by decide⟩), by norm_num⟩
  have t3 : VietaDescendStep 3 (11, 304, 9701) (11, 304, 331) :=
    ⟨Or.inr (Or.inr ⟨by norm_num, by decide⟩), by norm_num⟩
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by unfold IsGenMarkov; norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by unfold IsGenMarkov; norm_num⟩, by decide,
    Relation.ReflTransGen.head s1 (Relation.ReflTransGen.single s2),
    Relation.ReflTransGen.head t1 (Relation.ReflTransGen.head t2 (Relation.ReflTransGen.single t3)),
    isVietaRoot_of_bounds (Or.inr (by norm_num)) (Or.inr (by norm_num)) (Or.inr (by norm_num))⟩

/-- **Theorem 3(3) (Middle-Coordinate Vieta Flip Bridge at `(a, b) = (1, 14)`):**
`(1, 3, 4)` and `(1, 1, 4)` both satisfy `IsPosOrderedGenMarkov 1 14`; the top-coordinate
Vieta flip on `(1, 3, 4)` gives `1 * 1 * 3 - 4 = -1 < 1` (non-positive), whereas the
middle-coordinate Vieta flip reduces `(1, 3, 4)` directly to the Vieta root `(1, 1, 4)`. -/
theorem theorem3_3_middle_flip_bridge_1_14 :
    IsPosOrderedGenMarkov 1 14 1 3 4 ∧
    IsPosOrderedGenMarkov 1 14 1 1 4 ∧
    ((1 : ℤ) * 1 * 3 - 4 < 1) ∧
    VietaDescendStep 1 (1, 3, 4) (1, 1, 4) ∧
    VietaDescends 1 (1, 3, 4) (1, 1, 4) ∧
    IsVietaRoot 1 (1, 1, 4) := by
  have hstep : VietaDescendStep 1 (1, 3, 4) (1, 1, 4) :=
    ⟨Or.inr (Or.inl ⟨by norm_num, by decide⟩), by norm_num⟩
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by unfold IsGenMarkov; norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by unfold IsGenMarkov; norm_num⟩,
    by norm_num, hstep, Relation.ReflTransGen.single hstep,
    isVietaRoot_of_bounds (Or.inr (by norm_num)) (Or.inr (by norm_num)) (Or.inl (by norm_num))⟩

end MarkovUnicity
