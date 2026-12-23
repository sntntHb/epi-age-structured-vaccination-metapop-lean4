#!/usr/bin/env python3
"""Reproducible empirical validation of Age-Structured Optimal Priority Vaccination,
Simpson's Paradox in Crude Vaccine Effectiveness, and Metapopulation Border-Control
Thresholds against three public open datasets:
  1. Our World in Data (OWID) COVID-19 Vaccinations by Age Group
  2. JHU CSSE COVID-19 Global Confirmed Time Series
  3. JHU CSSE COVID-19 Global Deaths Time Series

Pure Python standard library only. Streams CSVs in memory (recording SHA-256 checksums
and URLs without leaving large raw files on disk) and writes `data/validation_results.json`.
"""

import csv
import datetime
import hashlib
import io
import json
import math
import pathlib
import statistics
import urllib.request

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT_JSON = ROOT / "data" / "validation_results.json"

DATASETS = {
    "owid_vax_by_age": {
        "name": "Our World in Data (OWID) COVID-19 Vaccinations by Age Group",
        "url": "https://raw.githubusercontent.com/owid/covid-19-data/master/public/data/vaccinations/vaccinations-by-age-group.csv",
        "citation": "Mathieu, E., Ritchie, H., Ortiz-Ospina, E., et al. (2021). A global database of COVID-19 vaccinations. Nature Human Behaviour, 5, 947-953.",
    },
    "jhu_global_confirmed": {
        "name": "JHU CSSE COVID-19 Global Confirmed Time Series",
        "url": "https://raw.githubusercontent.com/CSSEGISandData/COVID-19/master/csse_covid_19_data/csse_covid_19_time_series/time_series_covid19_confirmed_global.csv",
        "citation": "Dong, E., Du, H., & Gardner, L. (2020). An interactive web-based dashboard to track COVID-19 in real time. The Lancet Infectious Diseases, 20(5), 533-534.",
    },
    "jhu_global_deaths": {
        "name": "JHU CSSE COVID-19 Global Deaths Time Series",
        "url": "https://raw.githubusercontent.com/CSSEGISandData/COVID-19/master/csse_covid_19_data/csse_covid_19_time_series/time_series_covid19_deaths_global.csv",
        "citation": "Dong, E., Du, H., & Gardner, L. (2020). JHU CSSE COVID-19 Data Repository (Global Deaths).",
    },
}


def fetch_csv(key: str):
    meta = DATASETS[key]
    req = urllib.request.Request(meta["url"], headers={"User-Agent": "AgeMetapop-Validator/1.0"})
    with urllib.request.urlopen(req, timeout=60) as resp:
        raw = resp.read()
    sha256 = hashlib.sha256(raw).hexdigest()
    rows = list(csv.reader(io.StringIO(raw.decode("utf-8", errors="replace"))))
    return rows, {
        "name": meta["name"],
        "url": meta["url"],
        "citation": meta["citation"],
        "bytes": len(raw),
        "sha256": sha256,
        "rows": len(rows) - 1,
    }


def agg_country(rows):
    d = {}
    for r in rows[1:]:
        c = r[1]
        v = [int(float(x)) if x else 0 for x in r[4:]]
        d[c] = v if c not in d else [a + b for a, b in zip(d[c], v)]
    return d


def crude_ve(n1: float, n2: float, phi1: float, phi2: float, v1: float, v2: float, e: float) -> float:
    vax_pop = n1 * v1 + n2 * v2
    unvax_pop = n1 * (1.0 - v1) + n2 * (1.0 - v2)
    vax_rate = (n1 * v1 * (1.0 - e) * phi1 + n2 * v2 * (1.0 - e) * phi2) / vax_pop
    unvax_rate = (n1 * (1.0 - v1) * phi1 + n2 * (1.0 - v2) * phi2) / unvax_pop
    return 1.0 - vax_rate / unvax_rate


def main():
    v_rows, mv = fetch_csv("owid_vax_by_age")
    g_conf, mc = fetch_csv("jhu_global_confirmed")
    g_dead, md = fetch_csv("jhu_global_deaths")

    # Test 1: Empirical June 2021 Elderly-First Vaccination Asymmetry (OWID)
    by_loc_age = {}
    for r in v_rows[1:]:
        loc, dt, ag, _, pf = r[0], r[1], r[2], r[3], r[4]
        if "2021-06-01" <= dt <= "2021-06-30" and pf != "":
            by_loc_age.setdefault(loc, {})[ag] = (dt, float(pf))

    age_gap_countries = []
    spec_locs = [
        ("Norway", "18-24", "70-79", "80+"),
        ("Spain", "18-24", "70-79", "80+"),
        ("Denmark", "18-24", "70-79", "80+"),
        ("Sweden", "18-24", "70-79", "80+"),
        ("Italy", "18-24", "70-79", "80+"),
        ("Belgium", "18-24", "70-79", "80+"),
        ("France", "18-24", "70-79", "80+"),
    ]
    for loc, yg, e70, e80 in spec_locs:
        ags = by_loc_age.get(loc, {})
        # Fallback if 18-24 missing (e.g., Spain/Denmark use 18-24 or 20-29)
        y_key = yg if yg in ags else next((k for k in sorted(ags) if k.startswith(("18-", "20-", "25-"))), None)
        y_val = ags[y_key][1] if y_key else None
        v70 = ags[e70][1] if e70 in ags else None
        v80 = ags[e80][1] if e80 in ags else None
        v70_clamped = min(100.0, v70) if v70 is not None else None
        v80_clamped = min(100.0, v80) if v80 is not None else None
        gap = round((v70_clamped - y_val), 1) if (v70_clamped is not None and y_val is not None) else None
        age_gap_countries.append({
            "country": loc,
            "young_group": y_key,
            "young_full_vax_pct": round(y_val, 1) if y_val is not None else None,
            "age_70_79_full_vax_pct": round(v70, 1) if v70 is not None else None,
            "age_80plus_full_vax_pct": round(v80, 1) if v80 is not None else None,
            "elderly70_minus_young_pp": gap,
            "census_gt100_flag": bool((v80 or 0) > 100.0 or (v70 or 0) > 100.0),
        })

    # Test 2: Pre-Vax (2020) vs Post-Elderly-Vax (H2 2021 Delta & H1 2022 Omicron) CFR Collapse
    dates = g_conf[0][4:]
    conf, dead = agg_country(g_conf), agg_country(g_dead)
    i_20_s, i_20_e = dates.index("3/1/20"), dates.index("12/31/20")
    i_21_s, i_21_e = dates.index("7/1/21"), dates.index("12/31/21")
    i_22_s, i_22_e = dates.index("1/1/22"), dates.index("6/30/22")

    cfr_targets = [
        "United Kingdom", "Belgium", "Spain", "France", "Switzerland", "Sweden",
        "Italy", "Denmark", "Norway", "Japan", "Germany", "Korea, South", "US", "Chile",
    ]
    cfr_rows = []
    for c in cfr_targets:
        c20, d20 = conf[c][i_20_e] - conf[c][i_20_s], dead[c][i_20_e] - dead[c][i_20_s]
        c21, d21 = conf[c][i_21_e] - conf[c][i_21_s], dead[c][i_21_e] - dead[c][i_21_s]
        c22, d22 = conf[c][i_22_e] - conf[c][i_22_s], dead[c][i_22_e] - dead[c][i_22_s]
        r20 = 100.0 * d20 / max(1, c20)
        r21 = 100.0 * d21 / max(1, c21)
        r22 = 100.0 * d22 / max(1, c22)
        drop21 = 100.0 * (r21 - r20) / r20 if r20 > 0 else 0.0
        cfr_rows.append({
            "country": c,
            "cfr_2020_pct": round(r20, 2),
            "cfr_h2_2021_pct": round(r21, 2),
            "cfr_h1_2022_pct": round(r22, 2),
            "cfr_change_2020_to_h2_2021_pct": round(drop21, 1),
        })

    # Test 3: Simpson's Paradox Counterfactual under Observed June 2021 Uptake (n1=0.80, n2=0.20, v1=0.10)
    simpson_grid = []
    for ratio in [10, 30, 50, 100]:
        for e in [0.70, 0.80, 0.90]:
            cve_85 = crude_ve(0.80, 0.20, 0.001, 0.001 * ratio, 0.10, 0.85, e)
            cve_90 = crude_ve(0.80, 0.20, 0.001, 0.001 * ratio, 0.10, 0.90, e)
            simpson_grid.append({
                "ifr_ratio_phi2_phi1": ratio,
                "true_ve_pct": round(100.0 * e, 1),
                "crude_ve_at_v2_85_pct": round(100.0 * cve_85, 2),
                "crude_ve_at_v2_90_pct": round(100.0 * cve_90, 2),
                "sign_reversal_at_v2_90": cve_90 < 0.0,
            })

    # Test 4: Global Metapopulation Seeding Speed (186 countries, >= 10 cases in first 180d)
    arrivals = []
    for c, vals in conf.items():
        first10 = next((i for i, v in enumerate(vals[:180]) if v >= 10), None)
        if first10 is not None:
            arrivals.append((first10, c))
    arrivals.sort()
    days_only = [a[0] for a in arrivals]
    cdf = []
    for d in range(0, 161, 5):
        cdf.append({"day": d, "seeded_countries": sum(x <= d for x in days_only), "seeded_pct": round(100.0 * sum(x <= d for x in days_only) / len(days_only), 2)})

    border_delays = []
    for ban_pct, theta in [(50, 0.5), (90, 0.1), (99, 0.01), (99.9, 0.001)]:
        border_delays.append({
            "travel_reduction_pct": ban_pct,
            "residual_theta": theta,
            "delay_days_r015": round(math.log(1.0 / theta) / 0.15, 1),
            "delay_days_r020": round(math.log(1.0 / theta) / 0.20, 1),
            "delay_days_r025": round(math.log(1.0 / theta) / 0.25, 1),
        })

    results = {
        "generated_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "datasets": {
            "owid_vax_by_age": mv,
            "jhu_global_confirmed": mc,
            "jhu_global_deaths": md,
        },
        "test1_elderly_first_asymmetry_june2021": age_gap_countries,
        "test2_cfr_collapse_pre_vs_post_vax": cfr_rows,
        "test3_simpsons_paradox_grid": simpson_grid,
        "test4_global_seeding_and_border_delay": {
            "n_countries": len(days_only),
            "min_day": min(days_only),
            "q25_day": round(statistics.quantiles(days_only, n=4)[0], 1),
            "median_day": round(statistics.median(days_only), 1),
            "q75_day": round(statistics.quantiles(days_only, n=4)[2], 1),
            "max_day": max(days_only),
            "seeded_by_day65_count": sum(d <= 65 for d in days_only),
            "seeded_by_day65_pct": round(100.0 * sum(d <= 65 for d in days_only) / len(days_only), 1),
            "arrival_cdf": cdf,
            "border_ban_delay_table": border_delays,
        },
    }

    OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
    OUT_JSON.write_text(json.dumps(results, indent=2), encoding="utf-8")
    print(f"Wrote {OUT_JSON} ({OUT_JSON.stat().st_size} bytes)")
    for k, m in results["datasets"].items():
        print(f"  {k}: {m['bytes']} bytes, sha256={m['sha256'][:16]}...")


if __name__ == "__main__":
    main()
