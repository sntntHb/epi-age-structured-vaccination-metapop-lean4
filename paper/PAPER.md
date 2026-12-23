# Age-Structured Optimal Priority Vaccination, Simpson's Paradox in Crude Vaccine Effectiveness, and Metapopulation Border-Control Thresholds: Lean 4 Formalization and OWID/JHU Multi-Country Open-Data Validation

**Author:** Keito Takeyama  
**Date:** December 23, 2026  
**Repository:** [https://github.com/sntntHb/epi-age-structured-vaccination-metapop-lean4](https://github.com/sntntHb/epi-age-structured-vaccination-metapop-lean4)  
**Toolchain:** Lean 4.36.0 (`Init`-only, 1,697 lines, 165 theorems, 42 definitions, 503 audited declarations, 0 errors, 0 warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only)

---

## Abstract

Pandemic vaccination and border-control policy routinely face three sharp mathematical tensions: (i) whether scarce vaccines should prioritize **high-contact younger groups** (to suppress transmission) or **high-vulnerability elderly groups** (to directly prevent deaths); (ii) why **crude unstratified vaccine effectiveness (VE)** systematically understates — and can even reverse the sign of — true age-specific VE during elderly-first rollouts (**Simpson's Paradox**); and (iii) why **international travel bans** yield only logarithmic seeding delays and cannot prevent establishment in a locally supercritical region.

We formalize all three mechanisms in standalone Lean 4.36.0 (`AgeStructuredVaccinationMetapop.lean`, `Init`-only, 0 external imports, 503 audited declarations, standard axioms only) over an arbitrary ordered field (`AgeMetapopField K`) and cross-check via 10,000 randomized exact-rational trials (`verify_all.py`). Formally, we prove:
1. **Exact 2×2 Next-Generation Matrix (NGM) M-Matrix Criterion (`ngm_subcritical_implies_charPoly_pos_ge_one`):** $a < 1 \land d < 1 \land bc < (1 - a)(1 - d)$ guarantees strictly positive characteristic polynomial for all $\lambda \ge 1$ ($\rho(M) < 1$ without square roots).
2. **Scarce-Vaccine Priority Phase Transition (`core_first_strictly_beats_elderly_R0`, `mortality_priority_crossover_iff`):** For any scarce budget $B > 0$ and contact rates $c_1 > c_2$, Core-First strictly minimizes $R_{\mathrm{eff}}$ ($R_{\mathrm{eff}}^{\mathrm{Elderly}} - R_{\mathrm{eff}}^{\mathrm{Core}} = e B (c_1^2 - c_2^2)/(n_1 c_1 + n_2 c_2) > 0$), whereas mortality minimization undergoes an exact phase transition at critical IFR ratio $\Phi_{\mathrm{crit}} = a_1 / (a_2 (1 - \kappa))$ — mathematically separating **pediatric-first influenza vaccination** from **elderly-first COVID-19 vaccination**.
3. **Exact Simpson's Paradox in Crude VE (`simpsons_paradox_crudeVE_lt_trueVE`, `simpsons_paradox_negative_crudeVE_iff`):** Whenever older strata have higher baseline risk ($\phi_1 < \phi_2$) and higher uptake ($v_1 < v_2$), crude population VE strictly underestimates true efficacy ($\mathrm{VE}_{\mathrm{crude}} < e$), and we construct a machine-checked `RatQ` witness where true VE is **`+70%` in BOTH age groups** yet crude VE flips **strictly negative (`< 0`)**.
4. **2-Patch Metapopulation Border-Control Ceilings (`travel_ban_cannot_stop_supercritical_patch`, `border_ban_delay_strict_ceiling`):** No travel ban makes a locally supercritical destination patch ($R_2 \ge 1$) subcritical, and at $\rho = 6/5$, a 90% ban buys strictly `< 13` days and a 99% ban buys strictly `< 26` days.

Empirical evaluation against **Our World in Data (OWID) Vaccinations by Age Group** (73,291 rows) and **JHU CSSE Global Confirmed & Deaths** confirms: (a) `+62` to `+85 pp` elderly-first vaccination gaps across Europe in June 2021; (b) `68%`–`93%` CFR collapse from 2020 to H2 2021 Delta across high-elderly-uptake European nations; and (c) rapid global seeding across 186 countries (`74.2%` seeded within 65 days, median Day 54). Honest caveats regarding OWID census denominators (`>100%` in `80+`), testing/clinical-care/immunity confounders in CFR decline, and Chile's vaccine-type difference are documented explicitly.

---

## 1. Machine-Checked Theorems (`AgeStructuredVaccinationMetapop.lean`)

- **Theorem 1 (`ngm_subcritical_implies_charPoly_pos_ge_one`, `charPoly_proportionate_root`):** For $M = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$, `ngmSubcritical a b c d` ($a < 1 \land d < 1 \land bc < (1-a)(1-d)$) implies $p_M(\lambda) > 0$ for all $\lambda \ge 1$, certifying $\rho(M) < 1$ algebraically.
- **Theorem 2 (`core_first_strictly_beats_elderly_R0`):** Under proportionate mixing with $c_1 > c_2 > 0$, Core-First ($v_1 = B/n_1, v_2 = 0$) strictly beats Elderly-First ($v_1 = 0, v_2 = B/n_2$) for transmission suppression:
  $$R_{\mathrm{eff}}^{\mathrm{Elderly}} - R_{\mathrm{eff}}^{\mathrm{Core}} = \frac{e B (c_1^2 - c_2^2)}{n_1 c_1 + n_2 c_2} > 0.$$
- **Theorem 3 (`mortality_priority_crossover_iff`):** Under marginal attack rates $a_1, a_2 > 0$ and indirect core-to-elderly spillover protection $\kappa < 1$, Elderly-First strictly minimizes deaths **iff**
  $$\frac{\phi_2}{\phi_1} > \Phi_{\mathrm{crit}} := \frac{a_1}{a_2 (1 - \kappa)}.$$
- **Theorem 4 (`simpsons_paradox_crudeVE_lt_trueVE`, `witness3_simpsons_paradox_negative_crudeVE`):** For $0 < \phi_1 < \phi_2$, $0 < v_1 < v_2 < 1$, and $e < 1$, crude VE strictly satisfies $\mathrm{VE}_{\mathrm{crude}} < e$ via the exact covariance identity $(n_1 v_1 \phi_1 + n_2 v_2 \phi_2)(n_1(1-v_1) + n_2(1-v_2)) - (n_1(1-v_1)\phi_1 + n_2(1-v_2)\phi_2)(n_1 v_1 + n_2 v_2) = n_1 n_2 (v_2 - v_1)(\phi_2 - \phi_1) > 0$. At $n_1 = 4/5, n_2 = 1/5, \phi_2/\phi_1 = 50, v_1 = 1/10, v_2 = 9/10, e = 7/10$, crude VE is strictly negative despite `+70%` efficacy in both strata.
- **Theorem 5 (`travel_ban_cannot_stop_supercritical_patch`, `witness5_border_ban_delay_ceilings`):** Local $R_2 \ge 1$ prevents global subcriticality for any residual travel coupling; at $\rho = 6/5$, a 90% ban ($\theta = 1/10$) buys `< 13` days and a 99% ban ($\theta = 1/100$) buys `< 26` days.

![Figure 1: Elderly-First Rollout and Post-Vaccination CFR Collapse](../figures/fig1_elderly_vax_and_cfr_collapse.svg)

![Figure 2: Core-First vs Elderly-First Priority Phase Transition](../figures/fig2_priority_phase_transition.svg)

---

## 2. Multi-Country Real Open-Data Validation (OWID & JHU CSSE)

Reproduced by `scripts/validate_open_data.py` (`data/validation_results.json`, SHA-256 checksums verified):
- **Elderly-First Asymmetry (OWID June 2021):** Norway (`92.2%` in `70-79` vs `8.4%` in `18-24`, `+83.8 pp`), Spain (`94.5%` vs `<10%`), Denmark (`95.0%` vs `<10%`), Sweden (`82.3%` vs `6.3%`, `+76.0 pp`), Belgium (`76.0%` vs `10.1%`, `+65.9 pp`), France (`69.9%` vs `8.8%`, `+61.1 pp`), Italy (`53.4%` in `70-79` & `87.1%` in `80+` vs `10.2%`).
- **Pre-Vaccine (2020) vs. Post-Elderly-Vaccination (H2 2021 Delta) CFR Collapse:** UK `3.81% → 0.28%` (`-92.7%`), Belgium `3.02% → 0.31%` (`-89.7%`), Spain `2.64% → 0.34%` (`-87.1%`), France `2.42% → 0.32%` (`-86.8%`), Switzerland `1.74% → 0.23%` (`-86.8%`), Sweden `2.00% → 0.30%` (`-85.0%`), Italy `3.52% → 0.53%` (`-84.9%`), Denmark `0.79% → 0.14%` (`-82.3%`), Norway `0.88% → 0.19%` (`-78.4%`), Germany `1.92% → 0.61%` (`-68.2%`), US `1.73% → 1.06%` (`-38.7%`), Chile `2.73% → 2.63%` (`-3.7%`, later `0.89%` in H1 2022).
- **Global Seeding Speed (186 Countries):** Median arrival ($\ge 10$ cases) on **Day 54.0** (IQR `44.0`–`67.0`), with **`74.2%` (`138/186`)** seeded within 65 days of Jan 22, 2020.

![Figure 3: Simpson's Paradox in Crude Population VE](../figures/fig3_simpsons_paradox_ve.svg)

![Figure 4: Global 186-Country Seeding CDF and Border-Ban Delay Ceiling](../figures/fig4_global_seeding_border_delay.svg)

---

## 3. Scope, Empirical Caveats, and Limitations

1. **Formal vs. Empirical Scope:** Lean 4.36.0 machine-checks the mathematical theorems of the two-stratum NGM, priority-allocation, Simpson's paradox, and 2-patch border models — NOT causal attribution of national mortality declines to vaccination alone.
2. **Confounders in 2020→2021 CFR Decline:** Expanded 2021 testing (detecting more mild cases), improved clinical therapeutics (dexamethasone, antivirals), and prior infection immunity all contributed to CFR declines alongside elderly-first vaccination; Chile's smaller H2 2021 drop (`2.73% → 2.63%`) before mRNA boosters illustrates vaccine-platform heterogeneity.
3. **Census Denominator Artifacts:** OWID `80+` full-vaccination percentages exceed `100%` in Belgium (`104.1%`) and Denmark (`104.2%`) due to outdated census population denominators vs. registry dose counts; our plots clamp display at `100%` while preserving raw values in `data/validation_results.json`.

---

## 4. References

1. Diekmann, O., Heesterbeek, J. A. P., & Metz, J. A. J. (1990). On the definition and the computation of the basic reproduction ratio $R_0$. *J. Math. Biol.*, 28, 365–382.
2. Bubar, K. M., Reinholt, K., Kissler, S. M., et al. (2021). Model-informed COVID-19 vaccine prioritization strategies by age and serostatus. *Science*, 371(6532), 916–921.
3. Hollingsworth, T. D., Ferguson, N. M., & Anderson, R. M. (2006). Will travel restrictions control the international spread of pandemic influenza? *Nature Medicine*, 12, 497–499.
4. Mathieu, E., Ritchie, H., Ortiz-Ospina, E., et al. (2021). A global database of COVID-19 vaccinations. *Nature Human Behaviour*, 5, 947–953.
5. Dong, E., Du, H., & Gardner, L. (2020). An interactive web-based dashboard to track COVID-19 in real time. *The Lancet Infectious Diseases*, 20(5), 533–534.
