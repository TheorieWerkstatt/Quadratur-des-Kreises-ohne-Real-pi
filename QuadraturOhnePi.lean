import Mathlib

set_option exponentiation.threshold 20000
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace QuadraturOhnePi

open Real

-- ============================================================
-- 1. PROJEKTSTATUS
-- ============================================================

def projektInitialisiert : Bool := true

-- ============================================================
-- 2. ZERTIFIKATSTRUKTUR
-- ============================================================

structure QuadraturZertifikat where

  scale_pi : ℕ

  pi_lo_num : ℕ

  pi_hi_num : ℕ

  z_761 : ℕ

  z_10k : ℕ

  cert_pi_lo_pos :
    0 < pi_lo_num

  cert_scale_eq :
    scale_pi = 10 ^ 10020

  cert_761_unten :
    z_761 * 10 ^ (10020 - 761) ≤
      25 * pi_lo_num

  cert_761_oben :
    25 * pi_hi_num ≤
      (z_761 + 1) * 10 ^ (10020 - 761)

  cert_10k_unten :
    z_10k * 10 ^ (10020 - 10000) ≤
      25 * pi_lo_num

  cert_10k_oben :
    25 * pi_hi_num ≤
      (z_10k + 1) * 10 ^ (10020 - 10000)

-- ============================================================
-- 3. RATIONALE ZERTIFIKATSWERTE
-- ============================================================
    (cert : QuadraturZertifikat) : ℚ :=
  (cert.pi_hi_num : ℚ) /
    (cert.scale_pi : ℚ)

def prozent_761_rat
    (cert : QuadraturZertifikat) : ℚ :=
  (cert.z_761 : ℚ) /
    (10 ^ 761 : ℚ)

def prozent_10k_rat
    (cert : QuadraturZertifikat) : ℚ :=
  (cert.z_10k : ℚ) /
    (10 ^ 10000 : ℚ)

end QuadraturZertifikat

-- ============================================================
-- 4. KONSTRUKTIVER INTERVALLWERT
-- ============================================================

structure KonstruktivesPi
    (cert : QuadraturZertifikat) where

  val : ℝ

  h_lower :
    (cert.pi_lower : ℝ) < val

  h_upper :
    val < (cert.pi_upper : ℝ)

-- ============================================================
-- 5. POSITIVE UNTERGRENZE
-- ============================================================

lemma pi_lower_pos
    (cert : QuadraturZertifikat) :
    (0 : ℝ) < (cert.pi_lower : ℝ) := by

  have hnum :
      (0 : ℝ) < (cert.pi_lo_num : ℝ) := by
    exact_mod_cast cert.cert_pi_lo_pos

  have hscale :
      (0 : ℝ) < (cert.scale_pi : ℝ) := by
    rw [cert.cert_scale_eq]
    positivity

  dsimp [QuadraturZertifikat.pi_lower]

  push_cast

  exact div_pos hnum hscale

-- ============================================================
-- TEIL A
-- SYMBOLISCHE KREISFLAECHE UND QUADRATSEITE
-- ============================================================
    hdiff,
    abs_mul,
    abs_of_pos hd2
  ]

  have hlow :
      0 ≤ (25 * pi_val - approx) / 100 := by

    apply div_nonneg

    · linarith

    · norm_num

  have hupp :
      (25 * pi_val - approx) / 100 <
        1 / (100 * (10 : ℝ) ^ N) := by

    have h :
        25 * pi_val - approx <
          1 / (10 : ℝ) ^ N := by
      linarith

    calc
      (25 * pi_val - approx) / 100
          <
        (1 / (10 : ℝ) ^ N) / 100 :=
          div_lt_div_of_pos_right
            h
            (by norm_num)

      _ =
        1 / (100 * (10 : ℝ) ^ N) := by
          ring

  have hpositive :
      0 < 1 / (100 * (10 : ℝ) ^ N) := by
    positivity

  have habs :
      |(25 * pi_val - approx) / 100| <
        1 / (100 * (10 : ℝ) ^ N) := by

    rw [abs_lt]

    constructor

    · linarith

    · exact hupp

  exact
    mul_lt_mul_of_pos_left habs hd2

-- ============================================================
-- 8. ALLGEMEINE UNTERE ZERTIFIKATSGRENZE
-- ============================================================

    exact
      zertifikat_untere_grenze
        cert
        cert.z_10k
        10000
        (by omega)
        cert.cert_10k_unten

  have hcert_upper :
      25 * (cert.pi_upper : ℝ) ≤
        (cert.prozent_10k_rat : ℝ) +
          1 / (10 : ℝ) ^ 10000 := by

    dsimp [
      QuadraturZertifikat.prozent_10k_rat
    ]

    exact
      zertifikat_obere_grenze
        cert
        cert.z_10k
        10000
        (by omega)
        cert.cert_10k_oben

  have h_unten :
      (cert.prozent_10k_rat : ℝ) ≤
        25 * pi_k.val := by

    linarith [pi_k.h_lower]

  have h_oben :
      25 * pi_k.val <
        (cert.prozent_10k_rat : ℝ) +
          1 / (10 : ℝ) ^ 10000 := by

    linarith [pi_k.h_upper]

  exact
    allgemeiner_sicherheitskorridor
      pi_k.val
      d
      (cert.prozent_10k_rat : ℝ)
      10000
      hd
      h_unten
      h_oben

-- ============================================================
-- TEIL E
-- ARCHIMEDISCHE SPIRALE UND HOEHENSATZ
-- ============================================================
    let q : ℝ :=
      r

    let quadrat_seite : ℝ :=
      Real.sqrt (p * q)

    quadrat_seite =
      r * Real.sqrt pi_k.val ∧
    quadrat_seite ^ 2 =
      pi_k.val * r ^ 2 := by

  intro r_spirale p q quadrat_seite

  have hp :
      p = pi_k.val * r := by

    dsimp [p, r_spirale]

    ring

  have hpq :
      p * q = r ^ 2 * pi_k.val := by

    rw [hp]

    dsimp [q]

    ring

  have h_pi_pos :
      0 < pi_k.val :=
    lt_trans
      (pi_lower_pos cert)
      pi_k.h_lower

  constructor

  · dsimp [quadrat_seite]

    rw [hpq]

    rw [
      Real.sqrt_mul (sq_nonneg r)
    ]

    rw [
      Real.sqrt_sq (le_of_lt hr)
    ]

  · dsimp [quadrat_seite]

    have hpq_nonneg :
        0 ≤ p * q := by

      rw [hpq]

      exact
        mul_nonneg
          (sq_nonneg r)
          (le_of_lt h_pi_pos)

    rw [
      Real.sq_sqrt hpq_nonneg,
      hpq
    ]

    ring

-- ============================================================
-- AXIOM-AUDIT
-- ============================================================

#print axioms teil_A_kreisflaeche_und_quadratseite

#print axioms teil_B_kettenbruch_sprunggarantie

#print axioms teil_C_sicherheitskorridor_761

#print axioms teil_D_sicherheitskorridor_10000

#print axioms teil_E_archimedische_spirale_hoehensatz

end QuadraturOhnePi
