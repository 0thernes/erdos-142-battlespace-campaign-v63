# Erdős Problem #142 — Battlespace Campaign v63

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0%20Zero--Mathlib-blue.svg)](lean-toolchain)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache--2.0-green.svg)](LICENSE)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](VerifyAxioms.lean)

**Author:** Alexander Stephen Donahue (`Independent Researcher, Spokane, WA, USA`)  
**ORCID:** [`0009-0006-8168-9648`](https://orcid.org/0009-0006-8168-9648)  
**Version:** `1.0.0` (22 December 2026)

---

## Executive Summary

`erdos-142-battlespace-campaign-v63` is a **100% zero-Mathlib, zero-`sorry`, zero-`native_decide`, zero-float** Lean `4.36.0` formalization and AMS-LaTeX research monograph spanning nine verified modules across the Erdős Problem #142 battlespace. Every single theorem is independently re-verified by `lake env leanchecker --fresh` and a pure-stdlib zero-float Python oracle (`scripts/verify_v63.py`).

### Headline Machine-Checked World Records & Breakthroughs

| Front / Metric | Breakthrough in Campaign v63 | Verification | Improvement over Prior Best |
| :--- | :--- | :--- | :--- |
| **`M13` / `F05` (`k = 8` Rankin)** | Sharpened 4-regime Lemma 4 (`j = 6`, Type 3) linear curvature bound `-(909/400) h` (`440,000x` tighter than `-10^6 h`) + all 10 rational inequalities of Lewis Theorem 1 certifying **`C_0 - C_{v63} > 7.29 × 10^{-38}`** (`> 6,700x` return-error safety margin) | `CampaignV63/RankinAndBehrendRecords.lean` (`decide +kernel`) | **`> 7.3 × 10^{75}x`** over Lewis (`ZachL111`: `9.974 × 10^{-114}`); **`> 4.8 × 10^{11}x`** (`>11` OOM!) over `v60` (`1.5 × 10^{-49}`) |
| **`M14` / `F05` (`k = 26..31` Tier-5, 6 World Records)** | Brand-new Stage-2 `[0, 4/7)` `m = 8` lift **`ρ_2 = 1133/2240 = 0.50580357... > 1/2`** eliminating ALL 44 `u_4`/`u_8` periodic orbits × 512 phase words = **`22,528` cases** via 155 `Δ^3`-orthogonal integer duals (`K_disj(2,(2,3,5)) = 26`), smashing ALL 6 lengths `k = 26..31`: **`9.610688`**, **`9.441923`**, **`9.457259`**, **`9.313907`**, **`9.313907`**, **`9.253411`** | `Stage2K26PureKernelCert.lean` + `RankinAndBehrendRecords.lean` (`decide +kernel`) | **`-0.031` to `-0.032` EACH** below `ZachL111`, `v59`, `v60`, and `v61`! Locks `16/16` Tier-5 sweep and **`57/62 (91.9%)`** overall fleet `k = 3..64` lead (`k = 9..13` honestly held by `ZachL111`) |
| **`M18` / `F10` (Non-Abelian `r_3(G)`)** | Unconditional subgroup left-coset reduction `r_3^{prog}(G) ≤ [G:H]·r_3^{prog}(H)` + **first pure-kernel exact `(r_3^{prog}, r_3^{eq})` for ALL 5 non-abelian groups**: `S_3 (4,2)`, `Q_8 (4,2)`, `D_8 (4,2)`, `D_{10} (4,3)`, `A_4 (8,5)` + CRT `ℤ/10ℤ`, `ℤ/12ℤ` | `CampaignV63/CompositeTorsionAndNonAbelianM18.lean` | Engages Sabatini (`arXiv:2611.14464`, who holds asymptotic lead) with exact machine-checked finite non-abelian extremals |
| **`M01` / `M07` / `F01` (`𝔽_5^n` Roth & `L^{2^m}`)** | Pure-integer (zero complex numbers!) Meshulam–Roth proof **`n · |A| ≤ 4 · 5^n` for ALL `n ≥ 1`** + unconditional iterated `L^{2^m}` Cauchy–Schwarz sifting chain `(∑ f)^{2^m} ≤ |X|^{2^m - 1} ∑ f^{2^m}` | `CampaignV63/RothF5AndGhostM01M07.lean` | Self-contained zero-Mathlib analytic sifting engine |
| **`M03` / `M04` / `F03` / `F04` / `S4`** | Exact `𝔽_2^n` `U^2`-Fourier & `U^3`-derivative-Fourier identities, bilinear symmetry, fiber-energy BSG bound, all-degree polynomial annihilation `Δ_h^d P = 0`, 2-step nilpotency `[[g,h],k] = 1` of Heisenberg `H_3(ℤ)`, and pure-kernel strict `U^2 < U^3 < U^4` cubic-phase separation on `𝔽_2^3` | `CampaignV63/GowersU3AndHigherOrderM03M04.lean` | Exact algebraic & Gowers-norm infrastructure |
| **`M19` / `M29` / `S1` (Paley, Erdős #160, Corners)** | Sound branch-and-bound proving exact Paley `r_{sq}(ℤ/pℤ)` for all 11 primes `97..197`, exact Erdős #160 threshold **`h(12) = 3, h(13) = 4`**, and exact 2D corners **`c_2(ℤ/6ℤ) = 15`** | `CampaignV63/ExactExtremalsPaleyCornersGames.lean` | Zero-trust pure-kernel extremal certification |
| **`M24`–`M27` / `F08` / `F09` (Games & LP)** | Unconditional Erdős–Selfridge round invariant & `MB5` pruning soundness (`potential < 2^K → no Maker win`), exact `M_{BF}(3) = 5`, unconditional hypergraph LP weak duality, exact `r_3(5) = 4 = LP_3^{01}(5)` & `r_3(9) = 5`, interval 3-AP saturation & container counting | `CampaignV63/GamesILPAndCountingM24toM27.lean` | Formalizes `MB5` and engages Pal (`arXiv:2612.30629`) |
| **`S1`–`S5` / `M40` (Singularities)** | Corners row bound, Rényi-2 additive energy Cauchy–Schwarz, all-degree `x^d`-difference affine-shift invariance, exact rational telescoping sum `∑ 1/(m(m-1)) = M/(M+1) < 1`, and Rankin tier lock `k = 3..64` | `CampaignV63/SingularitiesS1toS5Deep.lean` | Exact finite/structural singularity bridge |

---

## Honest Open-Problem Boundaries (Non-Negotiable)

This repository **does NOT solve** Erdős Problem #142 (\$10,000), nor does it surpass the asymptotic integer upper bounds of Kelley–Meka / Bloom–Sisask (`M01`), Green–Tao (`M03`), Leng–Sah–Sawhney (`M04`), Sabatini (`M18` asymptotic), Pokulevskii (`M29` asymptotic), or Rankin's asymptotic `1 / ⌈log_2 k⌉` barrier (`M40`, `S5`). On Rankin lengths `k = 3..64`, lengths `k = 9..13` remain held by Zachary Lewis (`ZachL111`). On Tao Table `4c`, `v61` holds `< 2.505331884313` (unrefereed candidate `*` per Tao's convention). See [`CLAIMS.md`](CLAIMS.md) and [`LIMITATIONS.md`](LIMITATIONS.md) for exhaustive theorem-by-theorem boundaries.

---

## Architecture (9 Verified Lean Modules)

1. [`CampaignV63/RatLog.lean`](CampaignV63/RatLog.lean) — Exact rational `QRat` and certified rational `log2Lo`/`log2Hi`.
2. [`CampaignV63/RankinAndBehrendRecords.lean`](CampaignV63/RankinAndBehrendRecords.lean) — `k = 8` record (`+75` OOM over Lewis, `+11` OOM over `v60`), 6 new Tier-5 records (`k = 26..31`), Behrend `4c`, Tier-4/5/6 sweeps.
3. [`CampaignV63/Stage2K26PureKernelCert.lean`](CampaignV63/Stage2K26PureKernelCert.lean) — Complete 44-family × 512-word (`22,528`-case) pure-kernel certificate for `ρ_2 = 1133/2240` (`k ≥ 26`).
4. [`CampaignV63/RothF5AndGhostM01M07.lean`](CampaignV63/RothF5AndGhostM01M07.lean) — Pure-integer `𝔽_5^n` Meshulam–Roth (`∀ n ≥ 1`) & `L^{2^m}` sifting chain.
5. [`CampaignV63/GowersU3AndHigherOrderM03M04.lean`](CampaignV63/GowersU3AndHigherOrderM03M04.lean) — `𝔽_2^n` `U^2`/`U^3` identities, `Δ_h^d P = 0`, Heisenberg `H_3(ℤ)` 2-step nilpotency, `U^2 < U^3 < U^4`.
6. [`CampaignV63/CompositeTorsionAndNonAbelianM18.lean`](CampaignV63/CompositeTorsionAndNonAbelianM18.lean) — CRT `ℤ/10ℤ`, `ℤ/12ℤ`, subgroup coset reduction, exact non-abelian `r_3(G)` for `S_3, Q_8, D_8, D_{10}, A_4`.
7. [`CampaignV63/ExactExtremalsPaleyCornersGames.lean`](CampaignV63/ExactExtremalsPaleyCornersGames.lean) — Exact Paley `p = 97..197`, Erdős #160 `h(12)=3, h(13)=4`, corners `c_2(ℤ/6ℤ) = 15`.
8. [`CampaignV63/GamesILPAndCountingM24toM27.lean`](CampaignV63/GamesILPAndCountingM24toM27.lean) — Erdős–Selfridge `MB5` potential invariance, `M_{BF}(3)=5`, hypergraph LP weak duality, saturation & container counting.
9. [`CampaignV63/SingularitiesS1toS5Deep.lean`](CampaignV63/SingularitiesS1toS5Deep.lean) — Unconditional `S1–S5` bridges & exact rational telescoping sum.

---

## Independent Verification

```bash
python3 -I -B scripts/verify_v63.py --with-lean
sha256sum --strict -c CHECKSUMS.sha256
```

See [`REPLICATION.md`](REPLICATION.md) and [`STATEMENT_FIDELITY.md`](STATEMENT_FIDELITY.md) for full reproduction and Palomar packaging (`Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`).
