# Age-Structured Optimal Priority Vaccination, Simpson's Paradox in Crude VE, and Metapopulation Border-Control Thresholds (Lean 4 & OWID/JHU Validation)

[![Verify Lean 4](https://github.com/sntntHb/epi-age-structured-vaccination-metapop-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/epi-age-structured-vaccination-metapop-lean4/actions/workflows/verify.yml) [![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25569446.svg)](https://doi.org/10.5281/zenodo.25569446)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

A standalone Lean 4.36.0 mathematical epidemiology formalization and reproducible multi-country open-data validation study covering:
1. **Exact 2×2 Next-Generation Matrix (NGM) M-Matrix Elimination Criterion** (`a < 1 ∧ d < 1 ∧ b c < (1 - a)(1 - d) ⇒ ∀ λ ≥ 1, p_M(λ) > 0`);
2. **Scarce-Vaccine Priority Phase Transition** (Core-First strictly minimizes `R_eff` whenever `c_1 > c_2`, while mortality minimization flips across critical IFR ratio `Φ_crit = a_1 / (a_2 (1 - κ))` — mathematically separating pediatric-first influenza from elderly-first COVID-19);
3. **Exact Simpson's Paradox in Crude Vaccine Effectiveness** (`crudeVE < trueVE` universally whenever `φ_1 < φ_2` and `v_1 < v_2`, plus a certified `RatQ` witness with **`crudeVE < 0`** despite **`+70%` true efficacy in every age group**);
4. **2-Patch Metapopulation Border-Control Ceilings** (supercritical destination patches cannot be stopped by travel bans alone; at `ρ = 6/5`, 90% ban buys `< 13` days and 99% ban buys `< 26` days).

## Verification & Metrics

- **Standalone Lean 4.36.0 (`Init`-only):** [`AgeStructuredVaccinationMetapop.lean`](AgeStructuredVaccinationMetapop.lean) — `1,697` lines, `165` theorems, `42` definitions, **`503` audited declarations**, `0` errors, `0` warnings, `0` forbidden tokens, standard axioms `[propext, Classical.choice, Quot.sound]` only.
- **Independent Exact-Rational Verification:** [`verify_all.py`](verify_all.py) — `10,000` randomized `Fraction` trials + 5 certified `RatQ` witnesses.
- **Open-Data Empirical Validation:** [`scripts/validate_open_data.py`](scripts/validate_open_data.py) on OWID Vaccinations by Age Group (73,291 rows) and JHU CSSE Global Confirmed & Deaths (186 countries):
  - `+61` to `+84 pp` elderly-first full-vaccination gaps across European nations in June 2021;
  - `68%`–`93%` CFR decline from pre-vaccine 2020 to post-elderly-vaccination H2 2021 Delta across high-elderly-uptake European nations;
  - `74.2%` (`138/186`) of countries seeded ($\ge 10$ cases) within 65 days of Jan 22, 2020 (median Day `54.0`).

## Scope, Empirical Caveats & Limitations

This repository is a **mathematical epidemiology formalization and multi-country open-data validation study**, NOT a claim of resolving empirical epidemiology by formal proof alone. Empirical confounders (expanded 2021 testing, clinical-care improvements, prior infection immunity, Chile's vaccine-platform difference, and OWID `80+` census denominator lag `>100%`) are explicitly documented in [`paper/PAPER.md`](paper/PAPER.md).

## Reproducible Verification

```bash
lean AgeStructuredVaccinationMetapop.lean
python3 verify_all.py
python3 scripts/validate_open_data.py
python3 scripts/generate_figures.py
```

## Paper & Figures

- Manuscript: [`paper/PAPER.md`](paper/PAPER.md) | [`paper/manuscript.tex`](paper/manuscript.tex) | [`paper/manuscript.pdf`](paper/manuscript.pdf)
- Vector SVGs: [`figures/fig1_elderly_vax_and_cfr_collapse.svg`](figures/fig1_elderly_vax_and_cfr_collapse.svg), [`figures/fig2_priority_phase_transition.svg`](figures/fig2_priority_phase_transition.svg), [`figures/fig3_simpsons_paradox_ve.svg`](figures/fig3_simpsons_paradox_ve.svg), [`figures/fig4_global_seeding_border_delay.svg`](figures/fig4_global_seeding_border_delay.svg)

## Citation & Permanent Archive
- **Zenodo Version DOI (`v1.0.0`):** [`10.5281/zenodo.25569446`](https://doi.org/10.5281/zenodo.25569446)
- **Zenodo Concept DOI (all versions):** [`10.5281/zenodo.25569445`](https://doi.org/10.5281/zenodo.25569445)
