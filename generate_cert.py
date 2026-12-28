#!/usr/bin/env python3

"""
generate_cert.py

Deterministischer Generator fuer Zertifikat.lean.

Verwendet exakte rationale Machin-Partialsummen.

Autor: Arton Duraku
ORCID: 0009-0005-8245-2848
Lizenz: CC BY-NC 4.0
Copyright (c) 2026 Arton Duraku
"""

from fractions import Fraction
from pathlib import Path
import sys

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

SCALE_EXP = 10020
SCALE = 10 ** SCALE_EXP

N1 = 3600
N2 = 1058


def arctan_partial(m: int, count: int) -> Fraction:
    """
    Exakte rationale Partialsumme der Arkustangensreihe.
    """
    if m <= 0:
        raise ValueError("m muss positiv sein")

    if count < 0:
        raise ValueError("count darf nicht negativ sein")

    total = Fraction(0, 1)

    power = m

    for k in range(count):
        denominator = (2 * k + 1) * power

        if k % 2 == 0:
            total += Fraction(1, denominator)
        else:
            total -= Fraction(1, denominator)

        power *= m * m

    return total


def floor_fraction(value: Fraction) -> int:
    return value.numerator // value.denominator


def ceil_fraction(value: Fraction) -> int:
    return -((-value.numerator) // value.denominator)


def main() -> None:

    print("Berechne exakte Machin-Schranken...")

    atan5_lower = arctan_partial(5, 2 * N1)
    atan5_upper = arctan_partial(5, 2 * N1 + 1)

    atan239_lower = arctan_partial(239, 2 * N2)
    atan239_upper = arctan_partial(239, 2 * N2 + 1)

    pi_lower = (
        16 * atan5_lower
        - 4 * atan239_upper
    )

    pi_upper = (
        16 * atan5_upper
        - 4 * atan239_lower
    )

    assert pi_lower < pi_upper
    assert pi_lower > 0

    pi_lo_num = floor_fraction(pi_lower * SCALE)
    pi_hi_num = ceil_fraction(pi_upper * SCALE)

    assert Fraction(pi_lo_num, SCALE) <= pi_lower
    assert pi_upper <= Fraction(pi_hi_num, SCALE)

    def make_z(digits: int) -> int:

        factor = 10 ** (SCALE_EXP - digits)

        z = (25 * pi_lo_num) // factor

        assert z * factor <= 25 * pi_lo_num

        assert (
            25 * pi_hi_num
            <= (z + 1) * factor
        )

        return z

    z_761 = make_z(761)
    z_10k = make_z(10000)

    lean_code = f"""import Mathlib.Tactic.NormNum
import QuadraturOhnePi

set_option exponentiation.threshold 20000
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace ZertifikatDaten

open QuadraturOhnePi

def scale_pi_val : ℕ := 10 ^ {SCALE_EXP}

def pi_lo_num_val : ℕ := {pi_lo_num}

def pi_hi_num_val : ℕ := {pi_hi_num}

def z_761_val : ℕ := {z_761}

def z_10k_val : ℕ := {z_10k}

def meinZertifikat : QuadraturZertifikat where

  scale_pi := scale_pi_val

  pi_lo_num := pi_lo_num_val

  pi_hi_num := pi_hi_num_val

  z_761 := z_761_val

  z_10k := z_10k_val

  cert_pi_lo_pos := by
    norm_num [pi_lo_num_val]

  cert_scale_eq := by
    rfl

  cert_761_unten := by
    norm_num [z_761_val, pi_lo_num_val]

  cert_761_oben := by
    norm_num [z_761_val, pi_hi_num_val]

  cert_10k_unten := by
    norm_num [z_10k_val, pi_lo_num_val]

  cert_10k_oben := by
    norm_num [z_10k_val, pi_hi_num_val]

#print axioms meinZertifikat

end ZertifikatDaten
"""

    Path("Zertifikat.lean").write_text(
        lean_code,
        encoding="utf-8"
    )

    print("Zertifikat.lean erfolgreich erzeugt.")
    print("Skalierung:", SCALE_EXP)
    print("Untergrenze Stellen:", len(str(pi_lo_num)))
    print("Obergrenze Stellen:", len(str(pi_hi_num)))


if __name__ == "__main__":
    main()
