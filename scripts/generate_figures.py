#!/usr/bin/env python3
"""Generate four publication-quality vector SVG figures from `data/validation_results.json`.
Pure Python standard library only.
"""

import json
import math
import pathlib

ROOT = pathlib.Path(__file__).resolve().parent.parent
DATA_JSON = ROOT / "data" / "validation_results.json"
FIG_DIR = ROOT / "figures"

FONT = "system-ui, -apple-system, 'Segoe UI', Helvetica, Arial, sans-serif"


def esc(s: str) -> str:
    return s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


def svg_header(w: int, h: int, title: str) -> str:
    return (
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}">\n'
        f'  <title>{esc(title)}</title>\n'
        f'  <rect width="{w}" height="{h}" fill="#ffffff"/>\n'
        f'  <style>\n'
        f'    text {{ font-family: {FONT}; fill: #1f2937; }}\n'
        f'    .title {{ font-size: 14.5px; font-weight: 700; }}\n'
        f'    .subtitle {{ font-size: 10.6px; fill: #4b5563; }}\n'
        f'    .axis-label {{ font-size: 11px; font-weight: 600; }}\n'
        f'    .tick {{ font-size: 9.6px; fill: #374151; }}\n'
        f'    .legend {{ font-size: 9.6px; }}\n'
        f'    .note {{ font-size: 9.2px; fill: #4b5563; }}\n'
        f'  </style>\n'
    )


def make_fig1(res: dict) -> str:
    W, H = 760, 410
    out = [svg_header(W, H, "Figure 1: June 2021 Elderly-First Vaccination Asymmetry & Post-Vaccination CFR Collapse")]
    out.append('  <text x="20" y="24" class="title">Figure 1. Elderly-First Vaccination Rollout (OWID June 2021) &amp; CFR Collapse (JHU 2020→2021)</text>')
    out.append('  <text x="20" y="40" class="subtitle">Left: Full-vaccination coverage in age 70–79 vs. young adults (June 2021). Right: Pre-vaccine 2020 CFR vs. H2 2021 Delta CFR across 14 nations.</text>')

    # Panel A: Age-stratified full vax (June 2021)
    x0, y0, pw, ph = 78, 65, 290, 290
    out.append(f'  <rect x="{x0}" y="{y0}" width="{pw}" height="{ph}" fill="#f9fafb" stroke="#d1d5db"/>')
    for tick in [0, 25, 50, 75, 100]:
        xx = x0 + tick / 100.0 * pw
        out.append(f'  <line x1="{xx:.1f}" y1="{y0}" x2="{xx:.1f}" y2="{y0+ph}" stroke="#e5e7eb" stroke-dasharray="3,3"/>')
        out.append(f'  <text x="{xx:.1f}" y="{y0+ph+15}" text-anchor="middle" class="tick">{tick}%</text>')

    ages = res["test1_elderly_first_asymmetry_june2021"]
    rh = ph / len(ages)
    for idx, a in enumerate(ages):
        ry = y0 + idx * rh + 7
        v70 = min(100.0, a["age_70_79_full_vax_pct"] or 0.0)
        vy = min(100.0, a["young_full_vax_pct"] or 0.0)
        out.append(f'  <rect x="{x0}" y="{ry:.1f}" width="{v70/100*pw:.1f}" height="11" fill="#1d4ed8" rx="1.5"/>')
        out.append(f'  <rect x="{x0}" y="{ry+13:.1f}" width="{vy/100*pw:.1f}" height="11" fill="#f59e0b" rx="1.5"/>')
        out.append(f'  <text x="{x0-6}" y="{ry+16:.1f}" text-anchor="end" class="tick">{esc(a["country"])}</text>')
        out.append(f'  <text x="{x0+v70/100*pw+4:.1f}" y="{ry+9:.1f}" class="note">{v70:.0f}%</text>')

    out.append(f'  <rect x="{x0+135}" y="{y0+ph-44}" width="148" height="38" fill="#fff" fill-opacity="0.93" stroke="#d1d5db" rx="3"/>')
    out.append(f'  <rect x="{x0+141}" y="{y0+ph-37}" width="10" height="8" fill="#1d4ed8"/>')
    out.append(f'  <text x="{x0+155}" y="{y0+ph-30}" class="legend">Age 70–79 (June 2021)</text>')
    out.append(f'  <rect x="{x0+141}" y="{y0+ph-23}" width="10" height="8" fill="#f59e0b"/>')
    out.append(f'  <text x="{x0+155}" y="{y0+ph-16}" class="legend">Young adults (18–24)</text>')
    out.append(f'  <text x="{x0+pw/2}" y="{y0+ph+34}" text-anchor="middle" class="axis-label">Full Vaccination Coverage (%)</text>')

    # Panel B: 2020 CFR vs H2 2021 CFR across 14 nations
    bx0, by0, bpw, bph = 455, 65, 285, 290
    out.append(f'  <rect x="{bx0}" y="{by0}" width="{bpw}" height="{bph}" fill="#f9fafb" stroke="#d1d5db"/>')
    max_cfr = 4.0
    for tick in [0, 1, 2, 3, 4]:
        xx = bx0 + tick / max_cfr * bpw
        out.append(f'  <line x1="{xx:.1f}" y1="{by0}" x2="{xx:.1f}" y2="{by0+bph}" stroke="#e5e7eb" stroke-dasharray="3,3"/>')
        out.append(f'  <text x="{xx:.1f}" y="{by0+bph+15}" text-anchor="middle" class="tick">{tick}%</text>')

    cfrs = res["test2_cfr_collapse_pre_vs_post_vax"]
    short = {"United Kingdom": "UK", "Korea, South": "S. Korea", "Switzerland": "Switz."}
    rh2 = bph / len(cfrs)
    for idx, d in enumerate(cfrs):
        ry = by0 + idx * rh2 + 3
        w20 = min(d["cfr_2020_pct"], max_cfr) / max_cfr * bpw
        w21 = min(d["cfr_h2_2021_pct"], max_cfr) / max_cfr * bpw
        out.append(f'  <rect x="{bx0}" y="{ry:.1f}" width="{w20:.1f}" height="6.5" fill="#dc2626"/>')
        out.append(f'  <rect x="{bx0}" y="{ry+7.5:.1f}" width="{w21:.1f}" height="6.5" fill="#0f766e"/>')
        lbl = short.get(d["country"], d["country"])
        out.append(f'  <text x="{bx0-6}" y="{ry+11:.1f}" text-anchor="end" class="tick">{esc(lbl)}</text>')

    out.append(f'  <rect x="{bx0+136}" y="{by0+8}" width="141" height="38" fill="#fff" fill-opacity="0.93" stroke="#d1d5db" rx="3"/>')
    out.append(f'  <rect x="{bx0+142}" y="{by0+15}" width="10" height="7" fill="#dc2626"/>')
    out.append(f'  <text x="{bx0+156}" y="{by0+21}" class="legend">Pre-vax CFR (2020)</text>')
    out.append(f'  <rect x="{bx0+142}" y="{by0+29}" width="10" height="7" fill="#0f766e"/>')
    out.append(f'  <text x="{bx0+156}" y="{by0+35}" class="legend">Post-vax CFR (H2 2021)</text>')
    out.append(f'  <text x="{bx0+bpw/2}" y="{by0+bph+34}" text-anchor="middle" class="axis-label">Observed Case-Fatality Ratio (%)</text>')
    out.append("</svg>\n")
    return "\n".join(out)


def make_fig2(_res: dict) -> str:
    W, H = 760, 400
    out = [svg_header(W, H, "Figure 2: Priority Vaccination Phase Transition (Core-First vs Elderly-First)")]
    out.append('  <text x="20" y="24" class="title">Figure 2. Priority Vaccination Phase Transition: Core-First vs. Elderly-First Allocation</text>')
    out.append('  <text x="20" y="40" class="subtitle">Left: Core-First strictly minimizes R_eff for all c₁ &gt; c₂. Right: Mortality phase diagram Φ_crit = a₁ / (a₂ (1 − κ)) separating Influenza and COVID-19.</text>')

    # Panel A: R_eff(Core) vs R_eff(Elderly) as function of budget B in [0, 0.25] (n1=0.75, n2=0.25, c1=3, c2=1, e=0.8)
    x0, y0, pw, ph = 65, 65, 315, 270
    out.append(f'  <rect x="{x0}" y="{y0}" width="{pw}" height="{ph}" fill="#f9fafb" stroke="#d1d5db"/>')
    n1, n2, c1, c2, e = 0.75, 0.25, 3.0, 1.0, 0.8
    den = n1 * c1 + n2 * c2
    Bs = [i * 0.01 for i in range(26)]
    def sx(b): return x0 + b / 0.25 * pw
    def sy(r): return y0 + ph - (r - 1.5) / 1.5 * ph

    for tick in [1.5, 1.8, 2.1, 2.4, 2.7, 3.0]:
        yy = sy(tick)
        out.append(f'  <line x1="{x0}" y1="{yy:.1f}" x2="{x0+pw}" y2="{yy:.1f}" stroke="#e5e7eb" stroke-dasharray="3,3"/>')
        out.append(f'  <text x="{x0-6}" y="{yy+3:.1f}" text-anchor="end" class="tick">{tick:.1f}</text>')
    for b in [0.0, 0.05, 0.10, 0.15, 0.20, 0.25]:
        xx = sx(b)
        out.append(f'  <line x1="{xx:.1f}" y1="{y0+ph}" x2="{xx:.1f}" y2="{y0+ph+4}" stroke="#374151"/>')
        out.append(f'  <text x="{xx:.1f}" y="{y0+ph+16}" text-anchor="middle" class="tick">{int(b*100)}%</text>')

    pts_e = " ".join(f"{sx(b):.1f},{sy(((n1*c1*c1) + (n2 - e*b)*c2*c2)/den):.1f}" for b in Bs)
    pts_c = " ".join(f"{sx(b):.1f},{sy(((n1 - e*b)*c1*c1 + n2*c2*c2)/den):.1f}" for b in Bs)
    out.append(f'  <polyline points="{pts_e}" fill="none" stroke="#dc2626" stroke-width="2.3" stroke-dasharray="5,3"/>')
    out.append(f'  <polyline points="{pts_c}" fill="none" stroke="#0f766e" stroke-width="2.5"/>')
    out.append(f'  <rect x="{x0+12}" y="{y0+ph-56}" width="186" height="46" fill="#fff" fill-opacity="0.93" stroke="#d1d5db" rx="3"/>')
    out.append(f'  <line x1="{x0+18}" y1="{y0+ph-42}" x2="{x0+36}" y2="{y0+ph-42}" stroke="#dc2626" stroke-width="2.2" stroke-dasharray="5,3"/>')
    out.append(f'  <text x="{x0+42}" y="{y0+ph-39}" class="legend">Elderly-First R_eff</text>')
    out.append(f'  <line x1="{x0+18}" y1="{y0+ph-24}" x2="{x0+36}" y2="{y0+ph-24}" stroke="#0f766e" stroke-width="2.4"/>')
    out.append(f'  <text x="{x0+42}" y="{y0+ph-21}" class="legend">Core-First R_eff (strictly lower)</text>')
    out.append(f'  <text x="{x0+pw/2}" y="{y0+ph+34}" text-anchor="middle" class="axis-label">Scarce Vaccine Dose Supply B (% of Pop.)</text>')
    out.append(f'  <text x="18" y="{y0+ph/2}" text-anchor="middle" transform="rotate(-90 18 {y0+ph/2})" class="axis-label">Effective Reproduction Number R_eff</text>')

    # Panel B: Phase boundary Phi_crit(kappa) = (a1/a2) / (1 - kappa) for a1/a2 = 1.5, kappa in [0, 0.9]
    px0, py0, ppw, pph = 445, 65, 295, 270
    out.append(f'  <rect x="{px0}" y="{py0}" width="{ppw}" height="{pph}" fill="#f9fafb" stroke="#d1d5db"/>')
    def psx(k): return px0 + k / 0.95 * ppw
    def psy(phi): return py0 + pph - max(0.0, min(2.0, math.log10(max(1.0, phi)))) / 2.0 * pph

    for p in [1, 3, 10, 30, 100]:
        yy = psy(p)
        out.append(f'  <line x1="{px0}" y1="{yy:.1f}" x2="{px0+ppw}" y2="{yy:.1f}" stroke="#e5e7eb" stroke-dasharray="3,3"/>')
        out.append(f'  <text x="{px0-6}" y="{yy+3:.1f}" text-anchor="end" class="tick">{p}×</text>')
    for k in [0.0, 0.2, 0.4, 0.6, 0.8]:
        xx = psx(k)
        out.append(f'  <line x1="{xx:.1f}" y1="{py0+pph}" x2="{xx:.1f}" y2="{py0+pph+4}" stroke="#374151"/>')
        out.append(f'  <text x="{xx:.1f}" y="{py0+pph+16}" text-anchor="middle" class="tick">{k:.1f}</text>')

    ks = [i * 0.02 for i in range(47)]
    pts_b = " ".join(f"{psx(k):.1f},{psy(1.5 / (1.0 - k)):.1f}" for k in ks if 1.5 / (1.0 - k) <= 100.0)
    out.append(f'  <polyline points="{pts_b}" fill="none" stroke="#1e3a8a" stroke-width="2.5"/>')
    # Mark COVID-19 (50x, kappa=0.5) and Seasonal Flu (1.5x, kappa=0.5)
    out.append(f'  <circle cx="{psx(0.5):.1f}" cy="{psy(50):.1f}" r="5" fill="#dc2626" stroke="#fff"/>')
    out.append(f'  <text x="{psx(0.5)+8:.1f}" y="{psy(50)+4:.1f}" class="legend" fill="#b91c1c">COVID-19 (50×) → Elderly-First</text>')
    out.append(f'  <circle cx="{psx(0.5):.1f}" cy="{psy(1.5):.1f}" r="5" fill="#0f766e" stroke="#fff"/>')
    out.append(f'  <text x="{psx(0.5)+8:.1f}" y="{psy(1.5)+4:.1f}" class="legend" fill="#0f766e">Influenza (1.5×) → Core-First</text>')
    out.append(f'  <text x="{px0+12}" y="{py0+22}" class="axis-label" fill="#b91c1c">Elderly-First Minimizes Deaths</text>')
    out.append(f'  <text x="{px0+95}" y="{py0+pph-14}" class="axis-label" fill="#0f766e">Core-First Minimizes Both</text>')
    out.append(f'  <text x="{px0+ppw/2}" y="{py0+pph+34}" text-anchor="middle" class="axis-label">Indirect Core-to-Elderly Spillover Factor κ</text>')
    out.append(f'  <text x="{px0-36}" y="{py0+pph/2}" text-anchor="middle" transform="rotate(-90 {px0-36} {py0+pph/2})" class="axis-label">Age IFR Ratio φ₂ / φ₁ (log scale)</text>')
    out.append("</svg>\n")
    return "\n".join(out)


def make_fig3(_res: dict) -> str:
    W, H = 760, 400
    out = [svg_header(W, H, "Figure 3: Simpson's Paradox in Crude Vaccine Effectiveness")]
    out.append('  <text x="20" y="24" class="title">Figure 3. Exact Simpson’s Paradox in Crude Population VE Under Elderly-First Uptake</text>')
    out.append('  <text x="20" y="40" class="subtitle">True stratum-specific VE is identical in BOTH age groups (n₁=80%, n₂=20%, v₁=10%), yet crude VE collapses and flips NEGATIVE as elderly uptake v₂ rises.</text>')

    def cve(ratio, v2, e):
        n1, n2, v1, p1, p2 = 0.8, 0.2, 0.1, 0.001, 0.001 * ratio
        vr = (n1 * v1 * (1 - e) * p1 + n2 * v2 * (1 - e) * p2) / (n1 * v1 + n2 * v2)
        ur = (n1 * (1 - v1) * p1 + n2 * (1 - v2) * p2) / (n1 * (1 - v1) + n2 * (1 - v2))
        return 100.0 * (1.0 - vr / ur)

    # Panel A: Crude VE vs v2 in [0.1, 0.95] for true VE = 70%, across IFR ratios 10, 30, 50, 100
    x0, y0, pw, ph = 65, 65, 315, 270
    out.append(f'  <rect x="{x0}" y="{y0}" width="{pw}" height="{ph}" fill="#f9fafb" stroke="#d1d5db"/>')
    def sx(v2): return x0 + (v2 - 0.1) / 0.85 * pw
    def sy(ve): return y0 + ph - (max(-100.0, min(100.0, ve)) + 100.0) / 200.0 * ph

    for tick in [-100, -50, 0, 50, 70, 100]:
        yy = sy(tick)
        col = "#dc2626" if tick == 0 else ("#0f766e" if tick == 70 else "#e5e7eb")
        w_l = "1.4" if tick in (0, 70) else "1"
        out.append(f'  <line x1="{x0}" y1="{yy:.1f}" x2="{x0+pw}" y2="{yy:.1f}" stroke="{col}" stroke-width="{w_l}" stroke-dasharray="3,3"/>')
        out.append(f'  <text x="{x0-6}" y="{yy+3:.1f}" text-anchor="end" class="tick">{tick}%</text>')
    for v2 in [0.1, 0.3, 0.5, 0.7, 0.9]:
        xx = sx(v2)
        out.append(f'  <line x1="{xx:.1f}" y1="{y0+ph}" x2="{xx:.1f}" y2="{y0+ph+4}" stroke="#374151"/>')
        out.append(f'  <text x="{xx:.1f}" y="{y0+ph+16}" text-anchor="middle" class="tick">{int(v2*100)}%</text>')

    v2s = [0.1 + i * 0.02 for i in range(43)]
    specs = [(10, "#3b82f6", "φ₂/φ₁ = 10×"), (30, "#8b5cf6", "φ₂/φ₁ = 30×"), (50, "#ea580c", "φ₂/φ₁ = 50× (Witness 3)"), (100, "#dc2626", "φ₂/φ₁ = 100×")]
    for ratio, col, _ in specs:
        pts = " ".join(f"{sx(v):.1f},{sy(cve(ratio, v, 0.70)):.1f}" for v in v2s)
        out.append(f'  <polyline points="{pts}" fill="none" stroke="{col}" stroke-width="2.1"/>')
    # Mark Lean 4 Witness 3 (v2=0.9, ratio=50, true VE=70% -> crude VE < 0!)
    w3_val = cve(50, 0.9, 0.7)
    out.append(f'  <circle cx="{sx(0.9):.1f}" cy="{sy(w3_val):.1f}" r="4.5" fill="#ea580c" stroke="#fff"/>')
    out.append(f'  <rect x="{x0+10}" y="{y0+ph-74}" width="152" height="66" fill="#fff" fill-opacity="0.93" stroke="#d1d5db" rx="3"/>')
    for idx, (_, col, lbl) in enumerate(specs):
        yy = y0 + ph - 61 + idx * 15
        out.append(f'  <line x1="{x0+16}" y1="{yy}" x2="{x0+32}" y2="{yy}" stroke="{col}" stroke-width="2.1"/>')
        out.append(f'  <text x="{x0+38}" y="{yy+3}" class="legend">{esc(lbl)}</text>')
    out.append(f'  <text x="{x0+pw/2}" y="{y0+ph+34}" text-anchor="middle" class="axis-label">Elderly Vaccination Coverage v₂ (with v₁ = 10%)</text>')
    out.append(f'  <text x="16" y="{y0+ph/2}" text-anchor="middle" transform="rotate(-90 16 {y0+ph/2})" class="axis-label">Crude Unstratified VE (%) [True = 70%]</text>')

    # Panel B: Crude VE across true VE = 70%, 80%, 90% at v2 = 90%, v1 = 10%
    px0, py0, ppw, pph = 445, 65, 295, 270
    out.append(f'  <rect x="{px0}" y="{py0}" width="{ppw}" height="{pph}" fill="#f9fafb" stroke="#d1d5db"/>')
    ratios = [10, 30, 50, 100]
    for tick in [-100, -50, 0, 50, 100]:
        yy = sy(tick)
        col = "#dc2626" if tick == 0 else "#e5e7eb"
        out.append(f'  <line x1="{px0}" y1="{yy:.1f}" x2="{px0+ppw}" y2="{yy:.1f}" stroke="{col}" stroke-dasharray="3,3"/>')
        out.append(f'  <text x="{px0-6}" y="{yy+3:.1f}" text-anchor="end" class="tick">{tick}%</text>')

    gw = ppw / len(ratios)
    y_zero = sy(0)
    bar_cols = [(0.70, "#ef4444", "True 70%"), (0.80, "#f59e0b", "True 80%"), (0.90, "#0f766e", "True 90%")]
    for r_i, ratio in enumerate(ratios):
        gx = px0 + r_i * gw + 10
        for b_i, (e_val, col, _) in enumerate(bar_cols):
            val = cve(ratio, 0.90, e_val)
            yv = sy(val)
            ry = min(y_zero, yv)
            rh_b = max(2.0, abs(yv - y_zero))
            out.append(f'  <rect x="{gx + b_i*16:.1f}" y="{ry:.1f}" width="14" height="{rh_b:.1f}" fill="{col}"/>')
        out.append(f'  <text x="{gx+22:.1f}" y="{py0+pph+16}" text-anchor="middle" class="tick">{ratio}×</text>')

    out.append(f'  <rect x="{px0+10}" y="{py0+ph-56}" width="110" height="48" fill="#fff" fill-opacity="0.93" stroke="#d1d5db" rx="3"/>')
    for idx, (_, col, lbl) in enumerate(bar_cols):
        yy = py0 + ph - 44 + idx * 14
        out.append(f'  <rect x="{px0+16}" y="{yy-6}" width="10" height="8" fill="{col}"/>')
        out.append(f'  <text x="{px0+30}" y="{yy+1}" class="legend">{esc(lbl)}</text>')
    out.append(f'  <text x="{px0+ppw/2}" y="{py0+pph+34}" text-anchor="middle" class="axis-label">Age IFR Gradient φ₂ / φ₁ (at v₂ = 90%, v₁ = 10%)</text>')
    out.append("</svg>\n")
    return "\n".join(out)


def make_fig4(res: dict) -> str:
    W, H = 760, 400
    gs = res["test4_global_seeding_and_border_delay"]
    out = [svg_header(W, H, "Figure 4: Global 186-Country Seeding CDF & Border-Restriction Delay Ceiling")]
    out.append('  <text x="20" y="24" class="title">Figure 4. Global Metapopulation Seeding (186 Countries) &amp; Border-Ban Delay Ceiling</text>')
    out.append(f'  <text x="20" y="40" class="subtitle">Left: Empirical JHU arrival CDF (median Day {gs["median_day"]:.0f}; {gs["seeded_by_day65_pct"]:.1f}% seeded within 65d). Right: Logarithmic travel-ban delay Δt = ln(1/θ)/r.</text>')

    # Panel A: Empirical CDF across 186 countries
    x0, y0, pw, ph = 65, 65, 315, 270
    out.append(f'  <rect x="{x0}" y="{y0}" width="{pw}" height="{ph}" fill="#f9fafb" stroke="#d1d5db"/>')
    def sx(d): return x0 + d / 160.0 * pw
    def sy(p): return y0 + ph - p / 100.0 * ph

    for p in [0, 20, 40, 60, 80, 100]:
        yy = sy(p)
        out.append(f'  <line x1="{x0}" y1="{yy:.1f}" x2="{x0+pw}" y2="{yy:.1f}" stroke="#e5e7eb" stroke-dasharray="3,3"/>')
        out.append(f'  <text x="{x0-6}" y="{yy+3:.1f}" text-anchor="end" class="tick">{p}%</text>')
    for d in [0, 40, 80, 120, 160]:
        xx = sx(d)
        out.append(f'  <line x1="{xx:.1f}" y1="{y0+ph}" x2="{xx:.1f}" y2="{y0+ph+4}" stroke="#374151"/>')
        out.append(f'  <text x="{xx:.1f}" y="{y0+ph+16}" text-anchor="middle" class="tick">{d}</text>')

    pts = " ".join(f"{sx(pt['day']):.1f},{sy(pt['seeded_pct']):.1f}" for pt in gs["arrival_cdf"])
    out.append(f'  <polyline points="{pts}" fill="none" stroke="#1d4ed8" stroke-width="2.5"/>')
    xm = sx(gs["median_day"])
    out.append(f'  <line x1="{xm:.1f}" y1="{y0}" x2="{xm:.1f}" y2="{y0+ph}" stroke="#dc2626" stroke-dasharray="4,3"/>')
    out.append(f'  <text x="{xm+5:.1f}" y="{y0+20}" class="note" fill="#b91c1c">Median: Day {gs["median_day"]:.0f} (Mar 16)</text>')
    out.append(f'  <text x="{x0+pw/2}" y="{y0+ph+34}" text-anchor="middle" class="axis-label">Days Since 2020-01-22 (≥ 10 Cases)</text>')
    out.append(f'  <text x="18" y="{y0+ph/2}" text-anchor="middle" transform="rotate(-90 18 {y0+ph/2})" class="axis-label">Countries Seeded (% of 186)</text>')

    # Panel B: Border-ban delay table bar chart (50%, 90%, 99%, 99.9%)
    px0, py0, ppw, pph = 445, 65, 295, 270
    out.append(f'  <rect x="{px0}" y="{py0}" width="{ppw}" height="{pph}" fill="#f9fafb" stroke="#d1d5db"/>')
    max_d = 50.0
    def bsy(d): return py0 + pph - min(d, max_d) / max_d * pph
    for tick in [0, 10, 20, 30, 40, 50]:
        yy = bsy(tick)
        out.append(f'  <line x1="{px0}" y1="{yy:.1f}" x2="{px0+ppw}" y2="{yy:.1f}" stroke="#e5e7eb" stroke-dasharray="3,3"/>')
        out.append(f'  <text x="{px0-6}" y="{yy+3:.1f}" text-anchor="end" class="tick">{tick}d</text>')

    bdt = gs["border_ban_delay_table"]
    gw = ppw / len(bdt)
    for idx, row in enumerate(bdt):
        gx = px0 + idx * gw + 10
        vals = [(row["delay_days_r015"], "#3b82f6"), (row["delay_days_r020"], "#0f766e"), (row["delay_days_r025"], "#dc2626")]
        for bi, (dv, col) in enumerate(vals):
            yv = bsy(dv)
            out.append(f'  <rect x="{gx + bi*16:.1f}" y="{yv:.1f}" width="14" height="{py0+pph-yv:.1f}" fill="{col}"/>')
        out.append(f'  <text x="{gx+22:.1f}" y="{py0+pph+16}" text-anchor="middle" class="tick">{row["travel_reduction_pct"]}%</text>')

    out.append(f'  <rect x="{px0+10}" y="{py0+10}" width="140" height="48" fill="#fff" fill-opacity="0.93" stroke="#d1d5db" rx="3"/>')
    for idx, (col, lbl) in enumerate([("#3b82f6", "r = 0.15/d"), ("#0f766e", "r = 0.20/d"), ("#dc2626", "r = 0.25/d")]):
        yy = py0 + 23 + idx * 14
        out.append(f'  <rect x="{px0+16}" y="{yy-6}" width="10" height="8" fill="{col}"/>')
        out.append(f'  <text x="{px0+30}" y="{yy+1}" class="legend">{lbl}</text>')
    out.append(f'  <text x="{px0+ppw/2}" y="{py0+pph+34}" text-anchor="middle" class="axis-label">International Travel Reduction (1 − θ)</text>')
    out.append(f'  <text x="{px0-36}" y="{py0+pph/2}" text-anchor="middle" transform="rotate(-90 {px0-36} {py0+pph/2})" class="axis-label">Seeding Delay Bought (Days)</text>')
    out.append("</svg>\n")
    return "\n".join(out)


def main():
    res = json.loads(DATA_JSON.read_text(encoding="utf-8"))
    FIG_DIR.mkdir(parents=True, exist_ok=True)
    figs = {
        "fig1_elderly_vax_and_cfr_collapse.svg": make_fig1(res),
        "fig2_priority_phase_transition.svg": make_fig2(res),
        "fig3_simpsons_paradox_ve.svg": make_fig3(res),
        "fig4_global_seeding_border_delay.svg": make_fig4(res),
    }
    for name, content in figs.items():
        p = FIG_DIR / name
        p.write_text(content, encoding="utf-8")
        print(f"Wrote {p.name} ({len(content)} bytes)")


if __name__ == "__main__":
    main()
