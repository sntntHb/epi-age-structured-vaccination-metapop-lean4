#!/usr/bin/env python3
"""Build a self-contained print-ready HTML manuscript embedding all four vector SVG figures
for headless Chrome PDF compilation (`paper/manuscript.pdf`).
"""

import html
import json
import pathlib

ROOT = pathlib.Path(__file__).resolve().parent.parent
DATA = json.loads((ROOT / "data" / "validation_results.json").read_text(encoding="utf-8"))
FIG_DIR = ROOT / "figures"
OUT_HTML = ROOT / "paper" / "manuscript_print.html"


def load_svg(name: str) -> str:
    return (FIG_DIR / name).read_text(encoding="utf-8")


def main():
    cfr_rows = []
    for d in DATA["test2_cfr_collapse_pre_vs_post_vax"]:
        cfr_rows.append(
            f"<tr><td>{html.escape(d['country'])}</td><td>{d['cfr_2020_pct']:.2f}%</td>"
            f"<td><strong>{d['cfr_h2_2021_pct']:.2f}%</strong></td>"
            f"<td>{d['cfr_h1_2022_pct']:.2f}%</td>"
            f"<td><strong>{d['cfr_change_2020_to_h2_2021_pct']:+.1f}%</strong></td></tr>"
        )

    simp_rows = []
    for s in DATA["test3_simpsons_paradox_grid"]:
        flag = "<strong>NEGATIVE!</strong>" if s["sign_reversal_at_v2_90"] else "Underestimated"
        simp_rows.append(
            f"<tr><td>{s['ifr_ratio_phi2_phi1']}×</td><td>{s['true_ve_pct']:.0f}%</td>"
            f"<td>{s['crude_ve_at_v2_85_pct']:+.1f}%</td>"
            f"<td><strong>{s['crude_ve_at_v2_90_pct']:+.1f}%</strong></td><td>{flag}</td></tr>"
        )

    gs = DATA["test4_global_seeding_and_border_delay"]

    doc = f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8"/>
<title>Age-Structured Priority Vaccination, Simpson's Paradox in VE, and Border-Control Thresholds</title>
<style>
  @page {{ size: A4; margin: 17mm 16mm 17mm 16mm; }}
  body {{ font-family: 'Georgia', 'Times New Roman', serif; font-size: 10.1pt; line-height: 1.45; color: #111827; max-width: 780px; margin: 0 auto; }}
  h1 {{ font-size: 15.6pt; line-height: 1.25; text-align: center; margin-bottom: 6px; color: #0f172a; }}
  .meta {{ text-align: center; font-size: 9.3pt; color: #475569; margin-bottom: 14px; font-family: system-ui, sans-serif; }}
  .abstract {{ background: #f8fafc; border-left: 3.5px solid #1d4ed8; padding: 10px 14px; margin: 12px 0 16px 0; font-size: 9.5pt; }}
  h2 {{ font-size: 12pt; color: #0f172a; border-bottom: 1px solid #cbd5e1; padding-bottom: 3px; margin-top: 16px; page-break-after: avoid; }}
  .thm {{ background: #f9fafb; border: 1px solid #e2e8f0; border-left: 3px solid #0f766e; padding: 8px 12px; margin: 9px 0; page-break-inside: avoid; }}
  .thm-title {{ font-weight: 700; color: #0f172a; }}
  table {{ width: 100%; border-collapse: collapse; font-size: 8.6pt; margin: 10px 0 14px 0; font-family: system-ui, sans-serif; page-break-inside: avoid; }}
  th, td {{ border-bottom: 1px solid #e2e8f0; padding: 4.5px 6px; text-align: left; }}
  th {{ background: #f1f5f9; font-weight: 700; color: #0f172a; }}
  .fig {{ margin: 13px 0; text-align: center; page-break-inside: avoid; }}
  .fig svg {{ max-width: 100%; height: auto; }}
  .cap {{ font-size: 8.7pt; color: #475569; font-family: system-ui, sans-serif; margin-top: 4px; text-align: left; }}
  .caveat {{ background: #fffbeb; border: 1px solid #fde68a; border-left: 3.5px solid #d97706; padding: 9px 13px; margin: 10px 0; font-size: 9.4pt; page-break-inside: avoid; }}
  code {{ font-family: 'Consolas', monospace; font-size: 8.7pt; background: #f1f5f9; padding: 1px 3px; border-radius: 2px; }}
</style>
</head>
<body>
<h1>Age-Structured Optimal Priority Vaccination, Simpson's Paradox in Crude Vaccine Effectiveness, and Metapopulation Border-Control Thresholds:<br/>Lean 4 Formalization and OWID/JHU Open-Data Validation</h1>
<div class="meta">
  <strong>Keito Takeyama</strong> &nbsp;|&nbsp; December 23, 2026 &nbsp;|&nbsp; Release <code>v1.0.0</code><br/>
  Lean 4.36.0 (<code>Init</code>-only, 1,697 lines, 165 theorems, 503 audited declarations, 0 warnings, standard axioms only)<br/>
  Repository: <code>https://github.com/sntntHb/epi-age-structured-vaccination-metapop-lean4</code>
</div>

<div class="abstract">
  <strong>Abstract.</strong> We formalize and empirically evaluate three central mechanisms of age-structured and metapopulation epidemiology in standalone Lean 4.36.0 (<code>AgeStructuredVaccinationMetapop.lean</code>, 503 audited declarations, standard axioms only) cross-checked by 10,000 exact-rational trials: (1) the exact 2&times;2 next-generation matrix M-matrix elimination criterion (&rho;(<i>M</i>) &lt; 1 without square roots); (2) the scarce-vaccine priority phase transition showing Core-First strictly minimizes <i>R</i><sub>eff</sub> whenever <i>c</i><sub>1</sub> &gt; <i>c</i><sub>2</sub> while mortality minimization flips at critical IFR ratio &Phi;<sub>crit</sub> = <i>a</i><sub>1</sub>/(<i>a</i><sub>2</sub>(1&minus;&kappa;)); (3) universal Simpson's Paradox underestimation of crude vaccine effectiveness (VE<sub>crude</sub> &lt; <i>e</i>) and a certified <code>RatQ</code> witness where crude VE flips strictly negative despite +70% true efficacy in every age group; and (4) 2-patch border-control ceilings (&lt;13 days for 90% ban, &lt;26 days for 99% ban at &rho;=6/5). Validation against OWID age-stratified vaccination (73,291 rows) and JHU CSSE Global Confirmed/Deaths (186 countries) confirms +61 to +84 pp elderly-first gaps in June 2021, 68%–93% CFR declines across high-elderly-uptake European nations, and 74.2% global seeding within 65 days, while transparently documenting confounders and census-denominator artifacts.
</div>

<h2>1. Machine-Checked Theorems in Standalone Lean 4.36.0</h2>

<div class="thm">
  <span class="thm-title">Theorem 1 (2&times;2 NGM Elimination &amp; Priority Phase Transition — <code>ngm_subcritical_implies_charPoly_pos_ge_one</code>, <code>core_first_strictly_beats_elderly_R0</code>, <code>mortality_priority_crossover_iff</code>).</span>
  Over any ordered field <i>K</i>, <i>a</i> &lt; 1 &and; <i>d</i> &lt; 1 &and; <i>bc</i> &lt; (1&minus;<i>a</i>)(1&minus;<i>d</i>) guarantees <i>p<sub>M</sub></i>(&lambda;) &gt; 0 for all &lambda; &ge; 1. For scarce vaccine budget <i>B</i> &gt; 0 and <i>c</i><sub>1</sub> &gt; <i>c</i><sub>2</sub> &gt; 0, Core-First strictly minimizes <i>R</i><sub>eff</sub>, while Elderly-First strictly minimizes deaths iff &phi;<sub>2</sub>/&phi;<sub>1</sub> &gt; <i>a</i><sub>1</sub>/(<i>a</i><sub>2</sub>(1&minus;&kappa;)).
</div>

<div class="thm">
  <span class="thm-title">Theorem 2 (Simpson's Paradox in Crude VE &amp; Border-Control Ceilings — <code>simpsons_paradox_crudeVE_lt_trueVE</code>, <code>witness3_simpsons_paradox_negative_crudeVE</code>, <code>travel_ban_cannot_stop_supercritical_patch</code>).</span>
  Whenever 0 &lt; &phi;<sub>1</sub> &lt; &phi;<sub>2</sub> and 0 &lt; <i>v</i><sub>1</sub> &lt; <i>v</i><sub>2</sub> &lt; 1, crude population VE strictly satisfies VE<sub>crude</sub> &lt; <i>e</i>, and flips strictly negative at <i>n</i><sub>1</sub>=4/5, &phi;<sub>2</sub>/&phi;<sub>1</sub>=50, <i>v</i><sub>1</sub>=1/10, <i>v</i><sub>2</sub>=9/10, <i>e</i>=7/10. Locally supercritical destination patches (<i>R</i><sub>2</sub> &ge; 1) cannot be made subcritical by any travel restriction, and at &rho;=6/5 a 90% ban buys &lt;13 days while a 99% ban buys &lt;26 days.
</div>

<div class="fig">
  {load_svg("fig1_elderly_vax_and_cfr_collapse.svg")}
  <div class="cap"><strong>Figure 1.</strong> Real-world June 2021 OWID elderly-first vaccination asymmetry (left) and 2020 pre-vaccine vs. H2 2021 Delta CFR collapse across 14 countries (right).</div>
</div>

<div class="fig">
  {load_svg("fig2_priority_phase_transition.svg")}
  <div class="cap"><strong>Figure 2.</strong> Theoretical scarce-vaccine priority phase transition: Core-First strictly lowers <i>R</i><sub>eff</sub> (left), while mortality minimization flips across &Phi;<sub>crit</sub> = <i>a</i><sub>1</sub>/(<i>a</i><sub>2</sub>(1&minus;&kappa;)), separating pediatric-first influenza from elderly-first COVID-19 (right).</div>
</div>

<h2>2. Multi-Country Real Open-Data Validation (OWID &amp; JHU CSSE)</h2>

<table>
  <thead>
    <tr><th>Country</th><th>Pre-Vax CFR (2020)</th><th>Post-Vax CFR (H2 2021)</th><th>Omicron CFR (H1 2022)</th><th>2020 &rarr; H2 2021 Change</th></tr>
  </thead>
  <tbody>
    {"".join(cfr_rows)}
  </tbody>
</table>

<div class="fig">
  {load_svg("fig3_simpsons_paradox_ve.svg")}
  <div class="cap"><strong>Figure 3.</strong> Exact Simpson's Paradox collapse and negative sign reversal of crude unstratified VE under observed June 2021-like elderly-first uptake (<i>v</i><sub>1</sub> = 10%, <i>v</i><sub>2</sub> &rarr; 90%).</div>
</div>

<table>
  <thead>
    <tr><th>Age IFR Ratio &phi;<sub>2</sub>/&phi;<sub>1</sub></th><th>True VE (Both Strata)</th><th>Crude VE (<i>v</i><sub>2</sub> = 85%)</th><th>Crude VE (<i>v</i><sub>2</sub> = 90%)</th><th>Diagnostic Status</th></tr>
  </thead>
  <tbody>
    {"".join(simp_rows)}
  </tbody>
</table>

<div class="fig">
  {load_svg("fig4_global_seeding_border_delay.svg")}
  <div class="cap"><strong>Figure 4.</strong> Empirical JHU 186-country arrival CDF (median Day {gs['median_day']:.0f}; {gs['seeded_by_day65_pct']:.1f}% seeded within 65d, left) vs. logarithmic border-ban delay ceiling &Delta;<i>t</i> = ln(1/&theta;)/<i>r</i> (right).</div>
</div>

<h2>3. Scope, Empirical Caveats, and Limitations</h2>
<div class="caveat">
  <strong>Honest Scientific Boundaries &amp; Empirical Caveats:</strong>
  <ol style="margin: 5px 0 0 18px; padding: 0;">
    <li><strong>Formal vs. Empirical Scope:</strong> Lean 4.36.0 machine-checks the mathematical theorems of the deterministic NGM, priority-allocation, Simpson's paradox, and 2-patch equations, not causal attribution of national CFR declines to vaccination alone.</li>
    <li><strong>Confounders in 2020&rarr;2021 CFR Decline:</strong> Expanded 2021 testing, improved clinical care, and prior infection immunity contributed alongside elderly-first vaccination; Chile's smaller H2 2021 drop (&minus;3.7%) before mRNA boosters illustrates vaccine-platform differences.</li>
    <li><strong>OWID Census Denominators:</strong> Reported 80+ full-vaccination percentages exceed 100% in Belgium (104.1%) and Denmark (104.2%) due to census-denominator lag vs. registry counts.</li>
  </ol>
</div>

<h2>4. References</h2>
<ol style="font-size: 9pt; line-height: 1.4;">
  <li>Diekmann, O., Heesterbeek, J. A. P., &amp; Metz, J. A. J. (1990). On the definition and computation of <i>R</i><sub>0</sub>. <em>J. Math. Biol.</em>, 28, 365–382.</li>
  <li>Bubar, K. M., et al. (2021). Model-informed COVID-19 vaccine prioritization strategies by age and serostatus. <em>Science</em>, 371(6532), 916–921.</li>
  <li>Hollingsworth, T. D., Ferguson, N. M., &amp; Anderson, R. M. (2006). Will travel restrictions control the international spread of pandemic influenza? <em>Nature Medicine</em>, 12, 497–499.</li>
  <li>Mathieu, E., et al. (2021). A global database of COVID-19 vaccinations. <em>Nature Human Behaviour</em>, 5, 947–953.</li>
  <li>Dong, E., Du, H., &amp; Gardner, L. (2020). An interactive web-based dashboard to track COVID-19 in real time. <em>Lancet Infect. Dis.</em>, 20(5), 533–534.</li>
</ol>
</body>
</html>
"""
    OUT_HTML.write_text(doc, encoding="utf-8")
    print(f"Wrote {OUT_HTML} ({len(doc)} bytes)")


if __name__ == "__main__":
    main()
