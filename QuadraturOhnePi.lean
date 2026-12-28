import Mathlib

set_option maxHeartbeats 0
set_option maxRecDepth 4096

namespace QuadraturOhnePi

open Real

def projektInitialisiert : Bool := true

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

namespace QuadraturZertifikat

def pi_lower (cert : QuadraturZertifikat) : ℚ :=
  (cert.pi_lo_num : ℚ) /
    (cert.scale_pi : ℚ)

def pi_upper (cert : QuadraturZertifikat) : ℚ :=
  (cert.pi_hi_num : ℚ) /
    (cert.scale_pi : ℚ)

def prozent_761_rat
    (cert : QuadraturZertifikat) : ℚ :=
  (cert.z_761 : ℚ) / (10 ^ 761 : ℚ)

def prozent_10k_rat
    (cert : QuadraturZertifikat) : ℚ :=
  (cert.z_10k : ℚ) / (10 ^ 10000 : ℚ)

end QuadraturZertifikat

structure KonstruktivesPi
    (cert : QuadraturZertifikat) where
  val : ℝ
  h_lower :
    (cert.pi_lower : ℝ) < val
  h_upper :
    val < (cert.pi_upper : ℝ)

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

/- Teil A -/

theorem teil_A_kreisflaeche_und_quadratseite
    (pi_val d prozent : ℝ)
    (hp : prozent ≥ 0) :
    let A_kreis : ℝ :=
      pi_val * (d / 2) ^ 2
    let A_prozent : ℝ :=
      d ^ 2 * ((25 * pi_val) / 100)
    let a_quadrat : ℝ :=
      d * Real.sqrt (prozent / 100)
    A_prozent = A_kreis ∧
    a_quadrat ^ 2 =
      d ^ 2 * (prozent / 100) := by
  intro A_kreis A_prozent a_quadrat
  constructor
  · dsimp [A_prozent, A_kreis]
    ring
  · dsimp [a_quadrat]
    have hnonneg :
        0 ≤ prozent / 100 := by
      positivity
    rw [mul_pow, Real.sq_sqrt hnonneg]

/- Teil B -/

theorem teil_B_kettenbruch_sprunggarantie :
    let pi_approx_1 : ℚ := 22 / 7
    let pi_approx_2 : ℚ := 355 / 113
    (pi_approx_1 - pi_approx_2) = 1 / 791 ∧
    (25 * pi_approx_1 - 25 * pi_approx_2) =
      25 / 791 := by
  intro pi_approx_1 pi_approx_2
  constructor <;>
    norm_num [pi_approx_1, pi_approx_2]

/- Skalierung -/

private lemma div_ten_pow_sub
    (z N : ℕ)
    (hN : N ≤ 10020) :
    ((z * 10 ^ (10020 - N) : ℕ) : ℝ) /
        (10 : ℝ) ^ 10020
      =
    (z : ℝ) / (10 : ℝ) ^ N := by
  have hpow :
      (10 : ℝ) ^ 10020 =
        (10 : ℝ) ^ (10020 - N) *
          (10 : ℝ) ^ N := by
    rw [← pow_add, Nat.sub_add_cancel hN]
  have hnonzero :
      (10 : ℝ) ^ (10020 - N) ≠ 0 := by
    positivity
  push_cast
  rw [hpow]
  field_simp [hnonzero]
  ring

/- Gemeinsamer Fehlerkorridor -/

private theorem allgemeiner_sicherheitskorridor
    (pi_val d approx : ℝ)
    (N : ℕ)
    (hd : d ≠ 0)
    (h_unten : approx ≤ 25 * pi_val)
    (h_oben :
      25 * pi_val <
        approx + 1 / (10 : ℝ) ^ N) :
    |pi_val * (d / 2) ^ 2 -
        d ^ 2 * (approx / 100)|
      <
    d ^ 2 *
      (1 / (100 * (10 : ℝ) ^ N)) := by
  have hd2 :
      0 < d ^ 2 := sq_pos_of_ne_zero hd
  have hdiff :
      pi_val * (d / 2) ^ 2 -
          d ^ 2 * (approx / 100)
        =
      d ^ 2 * ((25 * pi_val - approx) / 100) := by
    ring
  rw [hdiff, abs_mul, abs_of_pos hd2]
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
          div_lt_div_of_pos_right h (by norm_num)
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
  exact mul_lt_mul_of_pos_left habs hd2

/- Allgemeine Zertifikatsgrenzen -/

private lemma zertifikat_untere_grenze
    (cert : QuadraturZertifikat)
    (z N : ℕ)
    (hN : N ≤ 10020)
    (hz :
      z * 10 ^ (10020 - N) ≤
        25 * cert.pi_lo_num) :
    ((z : ℚ) / (10 ^ N : ℚ) : ℝ) ≤
      25 * (cert.pi_lower : ℝ) := by
  have hscale :
      (0 : ℝ) < (10 : ℝ) ^ 10020 := by
    positivity
  have hz_real :
      ((z * 10 ^ (10020 - N) : ℕ) : ℝ) ≤
        ((25 * cert.pi_lo_num : ℕ) : ℝ) := by
    exact_mod_cast hz
  have hdiv :=
    div_le_div_of_nonneg_right
      hz_real (le_of_lt hscale)
  have hlhs :
      ((z * 10 ^ (10020 - N) : ℕ) : ℝ) /
          (10 : ℝ) ^ 10020
        =
      ((z : ℚ) / (10 ^ N : ℚ) : ℝ) := by
    rw [div_ten_pow_sub z N hN]
    push_cast
    rfl
  have hrhs :
      ((25 * cert.pi_lo_num : ℕ) : ℝ) /
          (10 : ℝ) ^ 10020
        =
      25 * (cert.pi_lower : ℝ) := by
    dsimp [QuadraturZertifikat.pi_lower]
    rw [cert.cert_scale_eq]
    push_cast
    ring
  rw [hlhs, hrhs] at hdiv
  exact hdiv

private lemma zertifikat_obere_grenze
    (cert : QuadraturZertifikat)
    (z N : ℕ)
    (hN : N ≤ 10020)
    (hz :
      25 * cert.pi_hi_num ≤
        (z + 1) * 10 ^ (10020 - N)) :
    25 * (cert.pi_upper : ℝ) ≤
      ((z : ℚ) / (10 ^ N : ℚ) : ℝ) +
        1 / (10 : ℝ) ^ N := by
  have hscale :
      (0 : ℝ) < (10 : ℝ) ^ 10020 := by
    positivity
  have hz_real :
      ((25 * cert.pi_hi_num : ℕ) : ℝ) ≤
        (((z + 1) * 10 ^ (10020 - N) : ℕ) : ℝ) := by
    exact_mod_cast hz
  have hdiv :=
    div_le_div_of_nonneg_right
      hz_real (le_of_lt hscale)
  have hlhs :
      ((25 * cert.pi_hi_num : ℕ) : ℝ) /
          (10 : ℝ) ^ 10020
        =
      25 * (cert.pi_upper : ℝ) := by
    dsimp [QuadraturZertifikat.pi_upper]
    rw [cert.cert_scale_eq]
    push_cast
    ring
  have hrhs :
      (((z + 1) * 10 ^ (10020 - N) : ℕ) : ℝ) /
          (10 : ℝ) ^ 10020
        =
      ((z : ℚ) / (10 ^ N : ℚ) : ℝ) +
        1 / (10 : ℝ) ^ N := by
    rw [div_ten_pow_sub (z + 1) N hN]
    push_cast
    ring
  rw [hlhs, hrhs] at hdiv
  exact hdiv

/- Teil C -/

theorem teil_C_sicherheitskorridor_761
    {cert : QuadraturZertifikat}
    (pi_k : KonstruktivesPi cert)
    (d : ℝ)
    (hd : d ≠ 0) :
    let approx_area : ℝ :=
      d ^ 2 *
        ((cert.prozent_761_rat : ℝ) / 100)
    let true_area : ℝ :=
      pi_k.val * (d / 2) ^ 2
    |true_area - approx_area| <
      d ^ 2 *
        (1 / (100 * (10 : ℝ) ^ 761)) := by
  intro approx_area true_area
  have hcert_lower :
      (cert.prozent_761_rat : ℝ) ≤
        25 * (cert.pi_lower : ℝ) := by
    exact zertifikat_untere_grenze
      cert cert.z_761 761
      (by omega)
      cert.cert_761_unten
  have hcert_upper :
      25 * (cert.pi_upper : ℝ) ≤
        (cert.prozent_761_rat : ℝ) +
          1 / (10 : ℝ) ^ 761 := by
    exact zertifikat_obere_grenze
      cert cert.z_761 761
      (by omega)
      cert.cert_761_oben
  have h_unten :
      (cert.prozent_761_rat : ℝ) ≤
        25 * pi_k.val := by
    linarith [pi_k.h_lower]
  have h_oben :
      25 * pi_k.val <
        (cert.prozent_761_rat : ℝ) +
          1 / (10 : ℝ) ^ 761 := by
    linarith [pi_k.h_upper]
  exact allgemeiner_sicherheitskorridor
    pi_k.val d
    (cert.prozent_761_rat : ℝ)
    761 hd h_unten h_oben

/- Teil D -/

theorem teil_D_sicherheitskorridor_10000
    {cert : QuadraturZertifikat}
    (pi_k : KonstruktivesPi cert)
    (d : ℝ)
    (hd : d ≠ 0) :
    let approx_area : ℝ :=
      d ^ 2 *
        ((cert.prozent_10k_rat : ℝ) / 100)
    let true_area : ℝ :=
      pi_k.val * (d / 2) ^ 2
    |true_area - approx_area| <
      d ^ 2 *
        (1 / (100 * (10 : ℝ) ^ 10000)) := by
  intro approx_area true_area
  have hcert_lower :
      (cert.prozent_10k_rat : ℝ) ≤
        25 * (cert.pi_lower : ℝ) := by
    exact zertifikat_untere_grenze
      cert cert.z_10k 10000
      (by omega)
      cert.cert_10k_unten
  have hcert_upper :
      25 * (cert.pi_upper : ℝ) ≤
        (cert.prozent_10k_rat : ℝ) +
          1 / (10 : ℝ) ^ 10000 := by
    exact zertifikat_obere_grenze
      cert cert.z_10k 10000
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
  exact allgemeiner_sicherheitskorridor
    pi_k.val d
    (cert.prozent_10k_rat : ℝ)
    10000 hd h_unten h_oben

/- Teil E -/

theorem teil_E_archimedische_spirale_hoehensatz
    {cert : QuadraturZertifikat}
    (pi_k : KonstruktivesPi cert)
    (r : ℝ)
    (hr : r > 0) :
    let r_spirale : ℝ → ℝ :=
      fun φ => r * φ
    let p : ℝ :=
      r_spirale (2 * pi_k.val) / 2
    let q : ℝ := r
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
    lt_trans (pi_lower_pos cert) pi_k.h_lower
  constructor
  · dsimp [quadrat_seite]
    rw [hpq]
    rw [Real.sqrt_mul (sq_nonneg r)]
    rw [Real.sqrt_sq (le_of_lt hr)]
  · dsimp [quadrat_seite]
    have hpq_nonneg :
        0 ≤ p * q := by
      rw [hpq]
      exact mul_nonneg
        (sq_nonneg r)
        (le_of_lt h_pi_pos)
    rw [Real.sq_sqrt hpq_nonneg, hpq]
    ring

#print axioms teil_A_kreisflaeche_und_quadratseite
#print axioms teil_B_kettenbruch_sprunggarantie
#print axioms teil_C_sicherheitskorridor_761
#print axioms teil_D_sicherheitskorridor_10000
#print axioms teil_E_archimedische_spirale_hoehensatz

end QuadraturOhnePi
