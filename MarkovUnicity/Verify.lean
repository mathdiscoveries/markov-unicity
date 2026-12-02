/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import MarkovUnicity

/-!
# Pure-Kernel Axiom & Type Verification for `MarkovUnicity`

Checks `#check @...` and `#print axioms ...` on 100% of public declarations (167 total)
across `MarkovUnicity.Basic` (73), `MarkovUnicity.UnitaryBounds` (24),
`MarkovUnicity.CompanionWidth` (29), and `MarkovUnicity.GeneralizedMarkov` (41),
including all 41 compared theorems declared in `Challenge.lean`.
Generated and checked by AI systems.
-/

-- === MarkovUnicity.Basic (73 declarations) ===
#check @MarkovUnicity.IsMarkovTriple
#print axioms MarkovUnicity.IsMarkovTriple
#check @MarkovUnicity.IsMarkovNumber
#print axioms MarkovUnicity.IsMarkovNumber
#check @MarkovUnicity.IsUniqueMarkov
#print axioms MarkovUnicity.IsUniqueMarkov
#check @MarkovUnicity.FrobeniusMarkovUnicity
#print axioms MarkovUnicity.FrobeniusMarkovUnicity
#check @MarkovUnicity.oddPart2
#print axioms MarkovUnicity.oddPart2
#check @MarkovUnicity.IsCharRoot
#print axioms MarkovUnicity.IsCharRoot
#check @MarkovUnicity.markov_pos
#print axioms MarkovUnicity.markov_pos
#check @MarkovUnicity.markov_eq_one_iff
#print axioms MarkovUnicity.markov_eq_one_iff
#check @MarkovUnicity.markov_eq_two_iff
#print axioms MarkovUnicity.markov_eq_two_iff
#check @MarkovUnicity.markov_not_three
#print axioms MarkovUnicity.markov_not_three
#check @MarkovUnicity.markov_not_four
#print axioms MarkovUnicity.markov_not_four
#check @MarkovUnicity.markov_eq_five_iff
#print axioms MarkovUnicity.markov_eq_five_iff
#check @MarkovUnicity.markov_ge_five_of_gt_two
#print axioms MarkovUnicity.markov_ge_five_of_gt_two
#check @MarkovUnicity.markov_eq_xy_cases
#print axioms MarkovUnicity.markov_eq_xy_cases
#check @MarkovUnicity.markov_eq_yz_cases
#print axioms MarkovUnicity.markov_eq_yz_cases
#check @MarkovUnicity.markov_strict_of_ge_five
#print axioms MarkovUnicity.markov_strict_of_ge_five
#check @MarkovUnicity.markov_vieta_descend
#print axioms MarkovUnicity.markov_vieta_descend
#check @MarkovUnicity.markov_y_ge_five_of_gt_five
#print axioms MarkovUnicity.markov_y_ge_five_of_gt_five
#check @MarkovUnicity.markov_pairwise_coprime
#print axioms MarkovUnicity.markov_pairwise_coprime
#check @MarkovUnicity.markov_not_dvd_three
#print axioms MarkovUnicity.markov_not_dvd_three
#check @MarkovUnicity.markov_number_not_dvd_three
#print axioms MarkovUnicity.markov_number_not_dvd_three
#check @MarkovUnicity.markov_not_dvd_four
#print axioms MarkovUnicity.markov_not_dvd_four
#check @MarkovUnicity.markov_number_not_dvd_four
#print axioms MarkovUnicity.markov_number_not_dvd_four
#check @MarkovUnicity.markov_odd_prime_dvd_mod_four
#print axioms MarkovUnicity.markov_odd_prime_dvd_mod_four
#check @MarkovUnicity.markov_coord_mod_four
#print axioms MarkovUnicity.markov_coord_mod_four
#check @MarkovUnicity.markov_number_mod_four
#print axioms MarkovUnicity.markov_number_mod_four
#check @MarkovUnicity.markov_even_xy_mod_four
#print axioms MarkovUnicity.markov_even_xy_mod_four
#check @MarkovUnicity.markov_even_mod_32
#print axioms MarkovUnicity.markov_even_mod_32
#check @MarkovUnicity.markov_number_even_mod_32
#print axioms MarkovUnicity.markov_number_even_mod_32
#check @MarkovUnicity.oddPart2_odd_and_mul
#print axioms MarkovUnicity.oddPart2_odd_and_mul
#check @MarkovUnicity.Mat2
#print axioms MarkovUnicity.Mat2
#check @MarkovUnicity.Mat2.mul
#print axioms MarkovUnicity.Mat2.mul
#check @MarkovUnicity.Mat2.tr
#print axioms MarkovUnicity.Mat2.tr
#check @MarkovUnicity.Mat2.IsSL2
#print axioms MarkovUnicity.Mat2.IsSL2
#check @MarkovUnicity.Mat2.one
#print axioms MarkovUnicity.Mat2.one
#check @MarkovUnicity.Mat2.cohnA
#print axioms MarkovUnicity.Mat2.cohnA
#check @MarkovUnicity.Mat2.cohnB
#print axioms MarkovUnicity.Mat2.cohnB
#check @MarkovUnicity.Mat2.mul_assoc
#print axioms MarkovUnicity.Mat2.mul_assoc
#check @MarkovUnicity.Mat2.mul_one
#print axioms MarkovUnicity.Mat2.mul_one
#check @MarkovUnicity.Mat2.one_mul
#print axioms MarkovUnicity.Mat2.one_mul
#check @MarkovUnicity.Mat2.isSL2_mul
#print axioms MarkovUnicity.Mat2.isSL2_mul
#check @MarkovUnicity.evalWord
#print axioms MarkovUnicity.evalWord
#check @MarkovUnicity.evalWord_append
#print axioms MarkovUnicity.evalWord_append
#check @MarkovUnicity.evalWord_nonempty_pos
#print axioms MarkovUnicity.evalWord_nonempty_pos
#check @MarkovUnicity.evalWord_injective
#print axioms MarkovUnicity.evalWord_injective
#check @MarkovUnicity.sbFrom
#print axioms MarkovUnicity.sbFrom
#check @MarkovUnicity.sbMid
#print axioms MarkovUnicity.sbMid
#check @MarkovUnicity.sbMid_sbFrom_bounds
#print axioms MarkovUnicity.sbMid_sbFrom_bounds
#check @MarkovUnicity.sbMid_sbFrom_injective
#print axioms MarkovUnicity.sbMid_sbFrom_injective
#check @MarkovUnicity.cohnFrom
#print axioms MarkovUnicity.cohnFrom
#check @MarkovUnicity.wordFrom
#print axioms MarkovUnicity.wordFrom
#check @MarkovUnicity.abelianize
#print axioms MarkovUnicity.abelianize
#check @MarkovUnicity.abelianize_append
#print axioms MarkovUnicity.abelianize_append
#check @MarkovUnicity.cohnFrom_append
#print axioms MarkovUnicity.cohnFrom_append
#check @MarkovUnicity.evalWord_wordFrom
#print axioms MarkovUnicity.evalWord_wordFrom
#check @MarkovUnicity.abelianize_wordFrom
#print axioms MarkovUnicity.abelianize_wordFrom
#check @MarkovUnicity.CohnInv
#print axioms MarkovUnicity.CohnInv
#check @MarkovUnicity.cohnInv_base
#print axioms MarkovUnicity.cohnInv_base
#check @MarkovUnicity.cohn_middle_relations
#print axioms MarkovUnicity.cohn_middle_relations
#check @MarkovUnicity.cohnInv_left
#print axioms MarkovUnicity.cohnInv_left
#check @MarkovUnicity.cohnInv_right
#print axioms MarkovUnicity.cohnInv_right
#check @MarkovUnicity.cohnFrom_inv
#print axioms MarkovUnicity.cohnFrom_inv
#check @MarkovUnicity.markov_exists_cohn
#print axioms MarkovUnicity.markov_exists_cohn
#check @MarkovUnicity.cohn_middle_injective
#print axioms MarkovUnicity.cohn_middle_injective
#check @MarkovUnicity.cohn_node_charRoot
#print axioms MarkovUnicity.cohn_node_charRoot
#check @MarkovUnicity.markov_exists_charRoot
#print axioms MarkovUnicity.markov_exists_charRoot
#check @MarkovUnicity.markov_charRoot_unique
#print axioms MarkovUnicity.markov_charRoot_unique
#check @MarkovUnicity.markov_triple_unique_of_charRoot
#print axioms MarkovUnicity.markov_triple_unique_of_charRoot
#check @MarkovUnicity.dvd_gcd_mul_gcd_of_dvd_mul
#print axioms MarkovUnicity.dvd_gcd_mul_gcd_of_dvd_mul
#check @MarkovUnicity.markov_collision_unitary_split
#print axioms MarkovUnicity.markov_collision_unitary_split
#check @MarkovUnicity.no_nontrivial_coprime_split_prime_pow
#print axioms MarkovUnicity.no_nontrivial_coprime_split_prime_pow
#check @MarkovUnicity.markov_unique_prime_pow
#print axioms MarkovUnicity.markov_unique_prime_pow
#check @MarkovUnicity.markov_unique_two_mul_prime_pow
#print axioms MarkovUnicity.markov_unique_two_mul_prime_pow

-- === MarkovUnicity.UnitaryBounds (24 declarations) ===
#check @MarkovUnicity.omegaNorm
#print axioms MarkovUnicity.omegaNorm
#check @MarkovUnicity.omegaNorm_mul
#print axioms MarkovUnicity.omegaNorm_mul
#check @MarkovUnicity.markov_hensel_quad
#print axioms MarkovUnicity.markov_hensel_quad
#check @MarkovUnicity.exists_markov_ordered_charRoot
#print axioms MarkovUnicity.exists_markov_ordered_charRoot
#check @MarkovUnicity.collision_sq_congruences
#print axioms MarkovUnicity.collision_sq_congruences
#check @MarkovUnicity.collision_reduced_norm
#print axioms MarkovUnicity.collision_reduced_norm
#check @MarkovUnicity.omegaNorm_vieta_descent
#print axioms MarkovUnicity.omegaNorm_vieta_descent
#check @MarkovUnicity.markov_collision_vieta_quadratic
#print axioms MarkovUnicity.markov_collision_vieta_quadratic
#check @MarkovUnicity.pow_four_mod_48_of_coprime_six
#print axioms MarkovUnicity.pow_four_mod_48_of_coprime_six
#check @MarkovUnicity.markov_odd_mod_48_admissible
#print axioms MarkovUnicity.markov_odd_mod_48_admissible
#check @MarkovUnicity.markov_even_mod_96_admissible
#print axioms MarkovUnicity.markov_even_mod_96_admissible
#check @MarkovUnicity.checkMod48Range
#print axioms MarkovUnicity.checkMod48Range
#check @MarkovUnicity.mod48_quad_lower_bound
#print axioms MarkovUnicity.mod48_quad_lower_bound
#check @MarkovUnicity.theorem1_odd_residue_72_73
#print axioms MarkovUnicity.theorem1_odd_residue_72_73
#check @MarkovUnicity.theorem1_odd_residue_63_58
#print axioms MarkovUnicity.theorem1_odd_residue_63_58
#check @MarkovUnicity.theorem1_odd_unitary_bound
#print axioms MarkovUnicity.theorem1_odd_unitary_bound
#check @MarkovUnicity.theorem1_even_unitary_bound
#print axioms MarkovUnicity.theorem1_even_unitary_bound
#check @MarkovUnicity.theorem1_unitary_collision_bounds
#print axioms MarkovUnicity.theorem1_unitary_collision_bounds
#check @MarkovUnicity.MarkovUniqueUpTo
#print axioms MarkovUnicity.MarkovUniqueUpTo
#check @MarkovUnicity.MarkovUniqueUpTo10Pow300
#print axioms MarkovUnicity.MarkovUniqueUpTo10Pow300
#check @MarkovUnicity.cofactor_unicity_of_bound_odd
#print axioms MarkovUnicity.cofactor_unicity_of_bound_odd
#check @MarkovUnicity.cofactor_unicity_of_bound_even
#print axioms MarkovUnicity.cofactor_unicity_of_bound_even
#check @MarkovUnicity.corollary1_1_odd
#print axioms MarkovUnicity.corollary1_1_odd
#check @MarkovUnicity.corollary1_1_even
#print axioms MarkovUnicity.corollary1_1_even

-- === MarkovUnicity.CompanionWidth (29 declarations) ===
#check @MarkovUnicity.companionM
#print axioms MarkovUnicity.companionM
#check @MarkovUnicity.companionD
#print axioms MarkovUnicity.companionD
#check @MarkovUnicity.companionS
#print axioms MarkovUnicity.companionS
#check @MarkovUnicity.IsNonFibNonPell
#print axioms MarkovUnicity.IsNonFibNonPell
#check @MarkovUnicity.isNonFibNonPell_iff_not_isSquare
#print axioms MarkovUnicity.isNonFibNonPell_iff_not_isSquare
#check @MarkovUnicity.markov_y_unique_of_x_z
#print axioms MarkovUnicity.markov_y_unique_of_x_z
#check @MarkovUnicity.companion_identities
#print axioms MarkovUnicity.companion_identities
#check @MarkovUnicity.markov_slope_x_eq_1
#print axioms MarkovUnicity.markov_slope_x_eq_1
#check @MarkovUnicity.markov_slope_x_eq_2
#print axioms MarkovUnicity.markov_slope_x_eq_2
#check @MarkovUnicity.markov_z_gt_15_mul_x
#print axioms MarkovUnicity.markov_z_gt_15_mul_x
#check @MarkovUnicity.markov_slope_x_ge_5
#print axioms MarkovUnicity.markov_slope_x_ge_5
#check @MarkovUnicity.markov_slope_x_ge_6
#print axioms MarkovUnicity.markov_slope_x_ge_6
#check @MarkovUnicity.markov_slope_x_ge_15
#print axioms MarkovUnicity.markov_slope_x_ge_15
#check @MarkovUnicity.markov_x_cases
#print axioms MarkovUnicity.markov_x_cases
#check @MarkovUnicity.theorem2_1_companion_bounds
#print axioms MarkovUnicity.theorem2_1_companion_bounds
#check @MarkovUnicity.companionD_ne_of_collision
#print axioms MarkovUnicity.companionD_ne_of_collision
#check @MarkovUnicity.companionS_ne_of_collision
#print axioms MarkovUnicity.companionS_ne_of_collision
#check @MarkovUnicity.theorem2_2_even_sum_bridge
#print axioms MarkovUnicity.theorem2_2_even_sum_bridge
#check @MarkovUnicity.theorem2_2_odd_minus_split
#print axioms MarkovUnicity.theorem2_2_odd_minus_split
#check @MarkovUnicity.theorem2_2_even_minus_split
#print axioms MarkovUnicity.theorem2_2_even_minus_split
#check @MarkovUnicity.theorem2_2_odd_plus_split
#print axioms MarkovUnicity.theorem2_2_odd_plus_split
#check @MarkovUnicity.nonFibNonPell_x_ge_five
#print axioms MarkovUnicity.nonFibNonPell_x_ge_five
#check @MarkovUnicity.theorem2_3_minus_width_bound
#print axioms MarkovUnicity.theorem2_3_minus_width_bound
#check @MarkovUnicity.theorem2_3_plus_width_bound
#print axioms MarkovUnicity.theorem2_3_plus_width_bound
#check @MarkovUnicity.theorem2_2_companion_splits
#print axioms MarkovUnicity.theorem2_2_companion_splits
#check @MarkovUnicity.theorem2_3_unicity_three_z_sub_two_eq_five_prime_pow
#print axioms MarkovUnicity.theorem2_3_unicity_three_z_sub_two_eq_five_prime_pow
#check @MarkovUnicity.theorem2_3_unicity_three_z_add_two_eq_five_prime_pow
#print axioms MarkovUnicity.theorem2_3_unicity_three_z_add_two_eq_five_prime_pow
#check @MarkovUnicity.witness_14701_theorem2_3
#print axioms MarkovUnicity.witness_14701_theorem2_3
#check @MarkovUnicity.witness_1325_triple_escapee
#print axioms MarkovUnicity.witness_1325_triple_escapee

-- === MarkovUnicity.GeneralizedMarkov (41 declarations) ===
#check @MarkovUnicity.IsGenMarkov
#print axioms MarkovUnicity.IsGenMarkov
#check @MarkovUnicity.IsPosOrderedGenMarkov
#print axioms MarkovUnicity.IsPosOrderedGenMarkov
#check @MarkovUnicity.IsStrictGenMarkov
#print axioms MarkovUnicity.IsStrictGenMarkov
#check @MarkovUnicity.genMarkov_rescale_iff
#print axioms MarkovUnicity.genMarkov_rescale_iff
#check @MarkovUnicity.genMarkov_flip_x
#print axioms MarkovUnicity.genMarkov_flip_x
#check @MarkovUnicity.genMarkov_flip_y
#print axioms MarkovUnicity.genMarkov_flip_y
#check @MarkovUnicity.genMarkov_flip_z
#print axioms MarkovUnicity.genMarkov_flip_z
#check @MarkovUnicity.sortTriple
#print axioms MarkovUnicity.sortTriple
#check @MarkovUnicity.sortTriple_ordered
#print axioms MarkovUnicity.sortTriple_ordered
#check @MarkovUnicity.sortTriple_sum
#print axioms MarkovUnicity.sortTriple_sum
#check @MarkovUnicity.sortTriple_pos
#print axioms MarkovUnicity.sortTriple_pos
#check @MarkovUnicity.sortTriple_genMarkov
#print axioms MarkovUnicity.sortTriple_genMarkov
#check @MarkovUnicity.sortTriple_of_le
#print axioms MarkovUnicity.sortTriple_of_le
#check @MarkovUnicity.sortTriple_rot_right
#print axioms MarkovUnicity.sortTriple_rot_right
#check @MarkovUnicity.VietaFlipStep
#print axioms MarkovUnicity.VietaFlipStep
#check @MarkovUnicity.VietaDescendStep
#print axioms MarkovUnicity.VietaDescendStep
#check @MarkovUnicity.VietaDescends
#print axioms MarkovUnicity.VietaDescends
#check @MarkovUnicity.IsVietaRoot
#print axioms MarkovUnicity.IsVietaRoot
#check @MarkovUnicity.vietaDescendStep_preserves
#print axioms MarkovUnicity.vietaDescendStep_preserves
#check @MarkovUnicity.vietaDescends_preserves
#print axioms MarkovUnicity.vietaDescends_preserves
#check @MarkovUnicity.chebV
#print axioms MarkovUnicity.chebV
#check @MarkovUnicity.chebV_ge_two_and_lt_succ
#print axioms MarkovUnicity.chebV_ge_two_and_lt_succ
#check @MarkovUnicity.chebV_strictMono
#print axioms MarkovUnicity.chebV_strictMono
#check @MarkovUnicity.chebV_mul
#print axioms MarkovUnicity.chebV_mul
#check @MarkovUnicity.chebV_genMarkov
#print axioms MarkovUnicity.chebV_genMarkov
#check @MarkovUnicity.theorem3_1_chebyshev_strict
#print axioms MarkovUnicity.theorem3_1_chebyshev_strict
#check @MarkovUnicity.theorem3_1_chebyshev_multiplicity
#print axioms MarkovUnicity.theorem3_1_chebyshev_multiplicity
#check @MarkovUnicity.theorem3_1_single_tree_123
#print axioms MarkovUnicity.theorem3_1_single_tree_123
#check @MarkovUnicity.theorem3_2_parabolic_family
#print axioms MarkovUnicity.theorem3_2_parabolic_family
#check @MarkovUnicity.theorem3_2_b5_single_root
#print axioms MarkovUnicity.theorem3_2_b5_single_root
#check @MarkovUnicity.theorem3_2_b5_unique_vieta_root
#print axioms MarkovUnicity.theorem3_2_b5_unique_vieta_root
#check @MarkovUnicity.theorem3_2_b5_all_descend
#print axioms MarkovUnicity.theorem3_2_b5_all_descend
#check @MarkovUnicity.zA3
#print axioms MarkovUnicity.zA3
#check @MarkovUnicity.bA3
#print axioms MarkovUnicity.bA3
#check @MarkovUnicity.zA3_six_mul
#print axioms MarkovUnicity.zA3_six_mul
#check @MarkovUnicity.theorem3_3_a3_infinite_primitive
#print axioms MarkovUnicity.theorem3_3_a3_infinite_primitive
#check @MarkovUnicity.theorem3_3_bA3_pos
#print axioms MarkovUnicity.theorem3_3_bA3_pos
#check @MarkovUnicity.theorem3_3_hyperbolic_b_neg30
#print axioms MarkovUnicity.theorem3_3_hyperbolic_b_neg30
#check @MarkovUnicity.theorem3_3_hyperbolic_b_neg132
#print axioms MarkovUnicity.theorem3_3_hyperbolic_b_neg132
#check @MarkovUnicity.theorem3_3_hyperbolic_b_neg3118494
#print axioms MarkovUnicity.theorem3_3_hyperbolic_b_neg3118494
#check @MarkovUnicity.theorem3_3_middle_flip_bridge_1_14
#print axioms MarkovUnicity.theorem3_3_middle_flip_bridge_1_14
