#!/usr/bin/env python3
"""Independent exact rational (`fractions.Fraction`) verification of all algebraic
theorems in `AgeStructuredVaccinationMetapop.lean`.

Runs 10,000 deterministic-seed randomized `Fraction` trials plus exact checks of all
five concrete `RatQ` pathogen and policy witnesses (including negative crude VE).
"""

import random
from fractions import Fraction


def charPoly(a: Fraction, b: Fraction, c: Fraction, d: Fraction, lam: Fraction) -> Fraction:
    return lam * lam - (a + d) * lam + (a * d - b * c)


def ngmReff(n1, n2, c1, c2, e, v1, v2) -> Fraction:
    return ((1 - e * v1) * n1 * c1 * c1 + (1 - e * v2) * n2 * c2 * c2) / (n1 * c1 + n2 * c2)


def deathsElderly(n1, n2, a1, a2, phi1, phi2, e, B) -> Fraction:
    return n1 * a1 * phi1 + (n2 - e * B) * a2 * phi2


def deathsCore(n1, n2, a1, a2, phi1, phi2, e, B, kappa) -> Fraction:
    return (n1 - e * B) * a1 * phi1 + (n2 - kappa * e * B) * a2 * phi2


def vaxRate(n1, n2, phi1, phi2, v1, v2, e) -> Fraction:
    return (n1 * v1 * (1 - e) * phi1 + n2 * v2 * (1 - e) * phi2) / (n1 * v1 + n2 * v2)


def unvaxRate(n1, n2, phi1, phi2, v1, v2) -> Fraction:
    return (n1 * (1 - v1) * phi1 + n2 * (1 - v2) * phi2) / (n1 * (1 - v1) + n2 * (1 - v2))


def crudeVE(n1, n2, phi1, phi2, v1, v2, e) -> Fraction:
    return 1 - vaxRate(n1, n2, phi1, phi2, v1, v2, e) / unvaxRate(n1, n2, phi1, phi2, v1, v2)


def verify_randomized(n_trials: int = 10_000) -> None:
    rng = random.Random(20261223)
    for _ in range(n_trials):
        # 1. 2x2 NGM M-matrix subcriticality
        a = Fraction(rng.randint(1, 90), 100)
        d = Fraction(rng.randint(1, 90), 100)
        bc_max = (1 - a) * (1 - d)
        b = Fraction(rng.randint(1, 50), 100)
        c = (bc_max * Fraction(rng.randint(1, 9), 10)) / b
        lam = Fraction(rng.randint(10, 50), 10)
        assert charPoly(a, b, c, d, lam) > 0
        # 2. Core-First strictly beats Elderly-First for R_eff
        n1 = Fraction(rng.randint(20, 80), 100)
        n2 = 1 - n1
        c2 = Fraction(rng.randint(1, 10), 10)
        c1 = c2 + Fraction(rng.randint(1, 30), 10)
        e = Fraction(rng.randint(1, 95), 100)
        B = min(n1, n2) * Fraction(rng.randint(1, 9), 10)
        rc = ngmReff(n1, n2, c1, c2, e, B / n1, Fraction(0))
        re = ngmReff(n1, n2, c1, c2, e, Fraction(0), B / n2)
        assert rc < re
        assert re - rc == e * B * (c1 * c1 - c2 * c2) / (n1 * c1 + n2 * c2)
        # 3. Mortality priority crossover iff
        a1 = Fraction(rng.randint(1, 50), 100)
        a2 = Fraction(rng.randint(1, 50), 100)
        phi1 = Fraction(rng.randint(1, 50), 1000)
        phi2 = Fraction(rng.randint(1, 500), 1000)
        kappa = Fraction(rng.randint(0, 80), 100)
        de = deathsElderly(n1, n2, a1, a2, phi1, phi2, e, B)
        dc = deathsCore(n1, n2, a1, a2, phi1, phi2, e, B, kappa)
        assert (de < dc) == (a1 / (a2 * (1 - kappa)) < phi2 / phi1)
        # 4. Simpson's Paradox universal underestimation: crudeVE < e
        p1 = Fraction(rng.randint(1, 20), 1000)
        p2 = p1 + Fraction(rng.randint(1, 200), 1000)
        v1 = Fraction(rng.randint(5, 45), 100)
        v2 = v1 + Fraction(rng.randint(5, 50), 100)
        if v2 < 1:
            cve = crudeVE(n1, n2, p1, p2, v1, v2, e)
            assert cve < e
            assert (cve < 0) == (unvaxRate(n1, n2, p1, p2, v1, v2) < vaxRate(n1, n2, p1, p2, v1, v2, e))


def verify_witnesses() -> None:
    # Witness 1: Core-First vs Elderly-First R_eff
    assert ngmReff(Fraction(3, 4), Fraction(1, 4), Fraction(3), Fraction(1), Fraction(4, 5), Fraction(4, 15), Fraction(0)) < \
           ngmReff(Fraction(3, 4), Fraction(1, 4), Fraction(3), Fraction(1), Fraction(4, 5), Fraction(0), Fraction(4, 5))
    # Witness 2: COVID-19 vs Influenza priority flip
    n1, n2, a1, a2, e, B, k = Fraction(4, 5), Fraction(1, 5), Fraction(3, 10), Fraction(2, 10), Fraction(4, 5), Fraction(1, 10), Fraction(1, 2)
    assert deathsElderly(n1, n2, a1, a2, Fraction(1, 1000), Fraction(50, 1000), e, B) < \
           deathsCore(n1, n2, a1, a2, Fraction(1, 1000), Fraction(50, 1000), e, B, k)
    assert deathsCore(n1, n2, a1, a2, Fraction(1, 1000), Fraction(1, 1000), e, B, k) < \
           deathsElderly(n1, n2, a1, a2, Fraction(1, 1000), Fraction(1, 1000), e, B)
    # Witness 3: Exact Negative Crude VE Simpson's Paradox despite +70% true VE in both strata
    cve = crudeVE(Fraction(4, 5), Fraction(1, 5), Fraction(1, 1000), Fraction(50, 1000), Fraction(1, 10), Fraction(9, 10), Fraction(7, 10))
    assert cve < 0
    # Witness 4: 2-Patch subcritical vs supercritical
    assert Fraction(1, 5) * Fraction(1, 5) < (1 - Fraction(3, 5)) * (1 - Fraction(3, 5))
    # Witness 5: Border-ban diminishing returns
    assert Fraction(1, 10) * Fraction(6, 5) ** 13 > 1
    assert Fraction(1, 100) * Fraction(6, 5) ** 26 > 1


if __name__ == "__main__":
    verify_randomized(10_000)
    verify_witnesses()
    print("ALL 10,000 RANDOMIZED FRACTION TRIALS + 5 RATQ WITNESSES PASSED.")
