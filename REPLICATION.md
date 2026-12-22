# Replication & Independent Verification Guide — Campaign v63

## Prerequisites
- **Lean 4:** `leanprover/lean4:v4.36.0` (automatically selected via `lean-toolchain` when `elan` is installed; **zero Mathlib dependencies** — builds offline in under 2 minutes).
- **Python:** Python `3.11+` standard library only (`fractions`, `json`, `ast`, `itertools` — zero third-party packages).
- **LaTeX (optional, to rebuild the monograph):** `tectonic` or TeX Live (`pdflatex`).

## Step 1: Verify File Integrity
```bash
sha256sum --strict -c CHECKSUMS.sha256
```

## Step 2: Run Complete Independent Verification (Zero-Float Oracle + Lean Kernel + Tamper Test)
```bash
python3 -I -B scripts/verify_v63.py --with-lean
```
This runs:
1. AST zero-float self-audit of `verify_v63.py`.
2. Exact rational verification of the `k = 8` record (`C_0 - C_{v63} > 7.29 × 10^{-38}`).
3. Exact 1680-scaled integer verification of all 44 families × 512 words = `22,528` cases of the Stage-2 `k = 26..31` lift (`ρ_2 = 1133/2240`) and degree-`≤ 2` orthogonality of all 155 duals.
4. Exact rational `log2Hi(7)` verification of all 6 new Tier-5 world records (`k = 26..31`).
5. Independent recomputation of non-abelian `r_3(G)` for `S_3, Q_8, D_8, D_{10}, A_4`, 11 Paley primes `97..197`, and `c_2(ℤ/6ℤ) = 15`.
6. Static Lean source scan (0 `sorry`, 0 `admit`, 0 `native_decide`, 0 custom axioms).
7. Fresh `lake build CampaignV63 VerifyAxioms Challenge Solution`, `lake env lean VerifyAxioms.lean`, `lake env leanchecker --fresh CampaignV63`, `lake env leanchecker --fresh Solution`, and live negative `sorry` tamper rejection.

## Step 3: Manual Lean Commands
```bash
lake build CampaignV63 VerifyAxioms Challenge Solution
lake env lean VerifyAxioms.lean
lake env leanchecker --fresh CampaignV63
lake env leanchecker --fresh Solution
```

## Step 4: Rebuild the AMS-LaTeX Monograph
```bash
cd paper
tectonic -X compile main.tex --outdir build --keep-intermediates
```
