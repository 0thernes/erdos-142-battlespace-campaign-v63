# Statement Fidelity Audit — Campaign v63

Every headline theorem in `CampaignV63` is checked against its mathematical textbook/paper statement to guarantee zero vacuous premises, zero weakened quantifiers, and zero hidden `sorry`/`native_decide`/custom axioms.

| Lean Theorem | Literal Mathematical Statement | Exact Match Check |
| :--- | :--- | :--- |
| `RankinAndBehrend.k8_lemma4_j6_exact_bound` | Exact 4-regime curvature bound `-(909/400) h` on `j = 6` Type-3 return intervals | Exact integer-cleared inequalities verified by `decide +kernel` |
| `RankinAndBehrend.k8_sharpened_lift_all_10_inequalities` | All 10 rational conditions of Lewis Theorem 1 at `h = 10^{-18}, M = 6·10^{16}, A = 8000, λ = 1/25000, R = 225·10^6` yielding `C_0 - C_{v63} > 7.29 × 10^{-38}` | Exact rational `QRat` check (`decide +kernel`); analytic Theorem 1 credited to Lewis (2026) |
| `Stage2K26Cert.s2_k26_all_44_families_22528_cases_certified` | Exact bucket density `1133/2240 > 1/2` in `[0, 4/7)`, all 44 periodic orbits × 512 phase words = `22,528` cases refuted by 155 `Δ^3`-orthogonal integer duals, `K_disj(2,(2,3,5)) = 26` | 100% pure-kernel (`decide +kernel`) + independently re-checked in `scripts/verify_v63.py` |
| `RankinAndBehrend.tier5_k26_to_31_six_new_world_records` | Certified `log2Hi(7)` rational upper bounds on `C_k` for `k = 26..31`: `9.610688, 9.441923, 9.457259, 9.313907, 9.313907, 9.253411` | Uses certified upper bound `log2Hi 7` (`RatLog.lean`) strictly dominating `log_2`; `decide +kernel` |
| `RothF5AndGhost.meshulam_roth_F5_all_n` | `∀ n ≥ 1, ∀ A ⊆ 𝔽_5^n` 3-AP-free, `n · |A| ≤ 4 · 5^n` | Universal over ALL `n : Nat` (`1 ≤ n`) and ALL duplicate-free lists `A` of length-`n` vectors over `{0..4}` |
| `RothF5AndGhost.higher_moment_sifting_chain` | `∀ m : Nat`, `(∑_{x ∈ X} f x)^{2^m} ≤ |X|^{2^m - 1} ∑_{x ∈ X} (f x)^{2^m}` for nonneg `f` | Universal over ALL finite `X`, nonneg `f : α → ℤ`, ALL `m : Nat` |
| `GowersU3AndHigherOrder.f2_u3_derivative_fourier_identity` | `∑_{h, ξ ∈ 𝔽_2^n} W(Δ_h f, ξ)^4 = 2^n · u3Norm8(f)` | Universal over ALL `n : Nat` and ALL `f : List Bool → Int` |
| `GowersU3AndHigherOrder.iterFwdDiff_evalPoly_zero` | `Δ_h^s P(x) = 0` for any integer polynomial `P` of degree `< s` | Universal over ALL `h, x : Int`, coefficient lists `cs`, and `s ≥ cs.length` |
| `GowersU3AndHigherOrder.Heis3.heis3_two_step_nilpotent` | `∀ g, h, k ∈ H_3(ℤ), [[g, h], k] = 1` | Exact 3×3 unipotent integer Heisenberg group, universal over `ℤ^9` |
| `CompositeAndNonAbelian.group_subgroup_coset_ap3_reduction` | Left-coset partition yields `r_3^{prog}(G) ≤ [G:H] · r_3^{prog}(H)` | Universal over arbitrary finite groups represented by associative tables with identity & inverses |
| `CompositeAndNonAbelian.exact_nonabelian_r3_S3_Q8_D8_D10` & `exact_nonabelian_r3_A4` | Exact `(r_3^{prog}, r_3^{eq})` for `S_3, Q_8, D_8, D_{10}, A_4` | Group axioms checked (`checkCayleyGroup`), explicit maximal witnesses + sound exhaustive upper bound `noMaskGe_sound` |
| `ExactExtremals.paley_exact_97_to_137` & `149_to_197` | Exact `r_{sq}(ℤ/pℤ) = α(P_p)` for all 11 primes `97..197` | Explicit QR-difference-free witnesses + formally proved branch-and-bound soundness `paleyNoIS_sound` |
| `ExactExtremals.erdos160_exact_h12_eq_3_and_h13_eq_4` | Exact `h(12) = 3` and `h(13) = 4` for Erdős #160 | Explicit 3-coloring witness for `N = 12`, 4-coloring for `N = 13`, + formally proved `noCanon3Coloring_sound` |
| `ExactExtremals.corners_Z6_exact_eq_15` | Exact `c_2(ℤ/6ℤ) = 15` | Explicit 15-point corner-free witness + canonical 9-orbit row-0 symmetry reduction + exhaustive DFS |
| `GamesILPAndCounting.erdos_selfridge_round_invariant` & `erdos_selfridge_no_maker_win_of_lt_pow2` | Optimal Breaker response keeps `Φ(K, F') ≤ Φ(K, F)`, and `Φ(K, F) < 2^K` forbids any empty winning set | Universal over ALL `K : Nat`, ALL duplicate-free hypergraphs `F` with edge sizes `≤ K`, ALL moves |
| `GamesILPAndCounting.hypergraph_lp_weak_duality` | `∑ c_v x_v ≤ ∑ cap_e y_e` under primal/dual feasibility | Universal over ALL finite `V, E` and nonneg integer weights `x, y` |
| `SingularitiesS1toS5.s5_telescoping_reciprocal_identity` & `strict_lt_one` | `∀ M : Nat, ∑_{m=2}^{M+1} 1/(m(m-1)) = M/(M+1) < 1` | Universal over ALL `M : Nat` in exact `QRat` |
