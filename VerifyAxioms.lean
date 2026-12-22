/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Axiom audit for all headline theorems in `erdos-142-battlespace-campaign-v63`.
Every theorem MUST depend strictly on a subset of `[propext, Classical.choice, Quot.sound]`
with ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, and ZERO custom axioms.
-/
import CampaignV63

-- Module 1 & 2 & 9: Rankin k = 8 (+75 orders of magnitude over Lewis, +11 over v60),
-- Stage-2 k = 26..31 pure-kernel 22,528-case cert, 6 Tier-5 world records, Behrend 4c, Tier-4/5/6 sweeps
#print axioms CampaignV63.RankinAndBehrend.k8_lemma4_j6_exact_bound
#print axioms CampaignV63.RankinAndBehrend.k8_sharpened_lift_all_10_inequalities
#print axioms CampaignV63.RankinAndBehrend.behrend_4c_v60_global_record
#print axioms CampaignV63.RankinAndBehrend.tier4_and_tier5_ten_new_world_records
#print axioms CampaignV63.RankinAndBehrend.tier5_k26_to_31_six_new_world_records
#print axioms CampaignV63.RankinAndBehrend.tier6_twenty_one_new_world_records_sweep
#print axioms CampaignV63.Stage2K26Cert.s2_k26_all_44_families_22528_cases_certified

-- Module 3: Pure-integer Meshulam–Roth on F_5^n (all n >= 1) + L^{2^m} sifting chain + Ghost Window
#print axioms CampaignV63.RothF5AndGhost.f5_integer_parseval
#print axioms CampaignV63.RothF5AndGhost.f5_integer_ap3_cubic_identity
#print axioms CampaignV63.RothF5AndGhost.meshulam_roth_F5_all_n
#print axioms CampaignV63.RothF5AndGhost.higher_moment_sifting_chain
#print axioms CampaignV63.RothF5AndGhost.adjacent_ghost_window_compression

-- Module 4: Gowers U^2/U^3 Fourier & derivative identities, Delta^d P = 0, Heisenberg H_3(Z), U^2 < U^3 < U^4
#print axioms CampaignV63.GowersU3AndHigherOrder.f2_u2_fourier_identity
#print axioms CampaignV63.GowersU3AndHigherOrder.f2_u3_derivative_fourier_identity
#print axioms CampaignV63.GowersU3AndHigherOrder.secondDerivPhase_symm
#print axioms CampaignV63.GowersU3AndHigherOrder.fiber_energy_cauchy_schwarz
#print axioms CampaignV63.GowersU3AndHigherOrder.iterFwdDiff_pow_zero
#print axioms CampaignV63.GowersU3AndHigherOrder.iterFwdDiff_evalPoly_zero
#print axioms CampaignV63.GowersU3AndHigherOrder.Heis3.heis3_two_step_nilpotent
#print axioms CampaignV63.GowersU3AndHigherOrder.cubic_phase_f2_3_gowers_hierarchy_separation

-- Module 5: CRT Z/10Z & Z/12Z, subgroup left-coset reduction, exact non-abelian r_3(G) for S_3, Q_8, D_8, D_10, A_4
#print axioms CampaignV63.CompositeAndNonAbelian.crt_10_and_12_isomorphisms
#print axioms CampaignV63.CompositeAndNonAbelian.group_subgroup_coset_ap3_reduction
#print axioms CampaignV63.CompositeAndNonAbelian.five_nonabelian_groups_verified
#print axioms CampaignV63.CompositeAndNonAbelian.exact_nonabelian_r3_S3_Q8_D8_D10
#print axioms CampaignV63.CompositeAndNonAbelian.exact_nonabelian_r3_A4

-- Module 6: Exact Paley primes 97..197, Erdős #160 h(12)=3 & h(13)=4, 2D corners c_2(Z/6Z)=15
#print axioms CampaignV63.ExactExtremals.paleyNoIS_sound
#print axioms CampaignV63.ExactExtremals.paley_exact_97_to_137
#print axioms CampaignV63.ExactExtremals.paley_exact_149_to_197
#print axioms CampaignV63.ExactExtremals.noCanon3Coloring_sound
#print axioms CampaignV63.ExactExtremals.erdos160_exact_h12_eq_3_and_h13_eq_4
#print axioms CampaignV63.ExactExtremals.corners_Z6_exact_eq_15

-- Module 7: Erdős–Selfridge MB5 potential invariance, M_BF(3)=5, Hypergraph LP weak duality, saturation & container bounds
#print axioms CampaignV63.GamesILPAndCounting.erdos_selfridge_round_invariant
#print axioms CampaignV63.GamesILPAndCounting.erdos_selfridge_no_maker_win_of_lt_pow2
#print axioms CampaignV63.GamesILPAndCounting.maker_breaker_3ap_threshold_exact_5
#print axioms CampaignV63.GamesILPAndCounting.hypergraph_lp_weak_duality
#print axioms CampaignV63.GamesILPAndCounting.exact_3ap_lp_duality_and_r3_9
#print axioms CampaignV63.GamesILPAndCounting.maximal_3ap_saturation_bound
#print axioms CampaignV63.GamesILPAndCounting.container_family_counting_bound

-- Module 8: Singularities S1–S5 bridges & telescoping reciprocal-sum convergence
#print axioms CampaignV63.SingularitiesS1toS5.s1_corners_row_bound
#print axioms CampaignV63.SingularitiesS1toS5.s2_additive_energy_cauchy_schwarz
#print axioms CampaignV63.SingularitiesS1toS5.s3_powDiffFree_shift_invariance
#print axioms CampaignV63.SingularitiesS1toS5.s5_telescoping_reciprocal_identity
#print axioms CampaignV63.SingularitiesS1toS5.s5_telescoping_strict_lt_one
#print axioms CampaignV63.SingularitiesS1toS5.s5_rankin_tier_lock_3_to_64
