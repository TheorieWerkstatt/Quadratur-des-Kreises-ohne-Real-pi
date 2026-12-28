#!/usr/bin/env python3
"""
Deterministischer Hochpräzisions-Generator für das Lean-4-Zertifikat (`Zertifikat.lean`).
Berechnet pi sowie pi/4 * 100 auf 10.100 Dezimalstellen mittels exakt gerundeter
Decimal-Arithmetik (Machins Formel) und exportiert geprüfte Schranken für `by norm_num`.

Autor:   Arton Duraku (ORCID: 0009-0005-8245-2848)
Lizenz:  CC BY-NC 4.0 (https://creativecommons.org)
Copyright (c) 2026 Arton Duraku
"""

import sys
from decimal import Decimal, getcontext, ROUND_FLOOR, ROUND_CEILING

if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)

def arctan_inv(m: int, prec: int) -> Decimal:
    """Berechnet arctan(1/m) mit garantierter Genauigkeit über alternierende Taylorreihe."""
    getcontext().prec = prec + 50
    m_dec = Decimal(m)
    m_sq = m_dec * m_dec
    term = Decimal(1) / m_dec
    total = term
    k = 1
    eps = Decimal(10) ** (-(prec + 30))
    while True:
        term = -term / m_sq
        add_term = term / Decimal(2 * k + 1)
        if abs(add_term) < eps:
            break
        total += add_term
        k += 1
    return total

def main() -> None:
    prec = 10100
    getcontext().prec = prec + 50

    pi_exact = Decimal(16) * arctan_inv(5, prec) - Decimal(4) * arctan_inv(239, prec)

    # 10.020 Dezimalstellen für das Pi-Intervall [pi_lo_num / 10^10020, pi_hi_num / 10^10020]
    scale_pi_exp = 10020
    scale_pi = Decimal(10) ** scale_pi_exp

    pi_lo_num = int((pi_exact * scale_pi).to_integral_value(rounding=ROUND_FLOOR)) - 2
    if hasattr(sys, "get_int_max_str_digits"):
        print("Python integer limit:", sys.get_int_max_str_digits())
    print("pi_lo_num digits:", len(str(pi_lo_num)))

    pi_hi_num = int((pi_exact * scale_pi).to_integral_value(rounding=ROUND_CEILING)) + 2

    # 761-Stellen-Zertifikat (für pi/4 * 100 = 25 * pi)
    z_761 = (25 * pi_lo_num) // (10 ** (scale_pi_exp - 761))
    assert z_761 * (10 ** (scale_pi_exp - 761)) <= 25 * pi_lo_num
    assert 25 * pi_hi_num <= (z_761 + 1) * (10 ** (scale_pi_exp - 761))

    # 10.000-Stellen-Zertifikat (für pi/4 * 100 = 25 * pi)
    z_10k = (25 * pi_lo_num) // (10 ** (scale_pi_exp - 10000))
    assert z_10k * (10 ** (scale_pi_exp - 10000)) <= 25 * pi_lo_num
    assert 25 * pi_hi_num <= (z_10k + 1) * (10 ** (scale_pi_exp - 10000))

    lean_code = f"""import Mathlib.Tactic.NormNum
import QuadraturOhnePi

/-
Automatisch generiertes Hochpräzisions-Zertifikat (`Zertifikat.lean`)
Erzeugt durch `generate_cert.py` (10.020 Stellen Pi-Intervall, 761 & 10.000 Stellen Korridor).
Vollständig maschinengeprüft durch `by norm_num`.

Autor:   Arton Duraku (ORCID: 0009-0005-8245-2848)
Lizenz:  CC BY-NC 4.0 (https://creativecommons.org)
Copyright (c) 2026 Arton Duraku
-/

set_option exponentiation.threshold 20000
set_option maxHeartbeats 0

namespace ZertifikatDaten

open QuadraturOhnePi

def scale_pi_val : ℕ := 10 ^ {scale_pi_exp}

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
  cert_pi_lo_pos := by norm_num [pi_lo_num_val]
  cert_scale_eq := by rfl
  cert_761_unten := by norm_num [z_761_val, pi_lo_num_val]
  cert_761_oben := by norm_num [z_761_val, pi_hi_num_val]
  cert_10k_unten := by norm_num [z_10k_val, pi_lo_num_val]
  cert_10k_oben := by norm_num [z_10k_val, pi_hi_num_val]

end ZertifikatDaten
"""

    with open("Zertifikat.lean", "w", encoding="utf-8") as f:
        f.write(lean_code)

    print("Erfolgreich erzeugt: Zertifikat.lean (10.020 Stellen Pi-Intervall, 761 & 10.000 Stellen Zertifikat)")

if __name__ == "__main__":
    main()
