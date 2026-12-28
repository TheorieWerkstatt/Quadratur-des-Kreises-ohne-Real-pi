import QuadraturOhnePi
import MachinExakt
import Zertifikat

/-
Formale Verifikation der Quadratur des Kreises in Lean 4 (End-to-End-Vollbeweis)
Verknüpft die zirkelschlussfreien Machin-Intervallschranken für `Real.pi` aus `MachinExakt`
mit dem maschinengeprüften 10.000-Stellen-Zertifikat aus `Zertifikat` und den fünf Teilen (A–E)
aus `QuadraturOhnePi` – komplett ohne `sorryAx` und ohne eigene Axiome.

Autor:   Arton Duraku (ORCID: 0009-0005-8245-2848)
Lizenz:  CC BY-NC 4.0 (https://creativecommons.org)
Copyright (c) 2026 Arton Duraku
-/

set_option exponentiation.threshold 20000
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace QuadraturVollbeweis

open QuadraturOhnePi
open MachinExakt
open ZertifikatDaten
open Finset

/-- Schnelle rationale Auswertung von `arctanInvPartialSum m K` über binäre Halbierung -/
lemma sum_range_split (f : ℕ → ℚ) (n : ℕ) :
    ∑ k ∈ range (2 * n), f k = (∑ k ∈ range n, f k) + (∑ k ∈ range n, f (n + k)) := by
  rw [two_mul, sum_range_add]

lemma cert_lower_lt_machin_10k :
    (piLowerMachin 3600 1058 : ℝ) > (meinZertifikat.pi_lower : ℝ) := by
  exact_mod_cast (by
    dsimp [QuadraturZertifikat.pi_lower, meinZertifikat, scale_pi_val, pi_lo_num_val,
      piLowerMachin, arctanInvLower, arctanInvUpper, arctanInvPartialSum]
    norm_num : piLowerMachin 3600 1058 > meinZertifikat.pi_lower)

lemma machin_lt_cert_upper_10k :
    (meinZertifikat.pi_upper : ℝ) > (piUpperMachin 3600 1058 : ℝ) := by
  exact_mod_cast (by
    dsimp [QuadraturZertifikat.pi_upper, meinZertifikat, scale_pi_val, pi_hi_num_val,
      piUpperMachin, arctanInvLower, arctanInvUpper, arctanInvPartialSum]
    norm_num : meinZertifikat.pi_upper > piUpperMachin 3600 1058)

noncomputable def real_pi_instanz : KonstruktivesPi meinZertifikat where
  val := Real.pi
  h_lower := lt_trans cert_lower_lt_machin_10k (pi_exact_interval_soundness 3600 1058).1
  h_upper := lt_trans (pi_exact_interval_soundness 3600 1058).2 machin_lt_cert_upper_10k

theorem real_pi_teil_C_sicherheitskorridor_761 (d : ℝ) (hd : d ≠ 0) :
    let approx_area : ℝ := d ^ 2 * ((meinZertifikat.prozent_761_rat : ℝ) / 100)
    let true_area   : ℝ := Real.pi * (d / 2) ^ 2

    |true_area - approx_area| < d ^ 2 * (1 / (100 * (10 : ℝ) ^ 761)) := by
  exact teil_C_sicherheitskorridor_761 real_pi_instanz d hd

theorem real_pi_teil_D_sicherheitskorridor_10000 (d : ℝ) (hd : d ≠ 0) :
    let approx_area : ℝ := d ^ 2 * ((meinZertifikat.prozent_10k_rat : ℝ) / 100)
    let true_area   : ℝ := Real.pi * (d / 2) ^ 2

    |true_area - approx_area| < d ^ 2 * (1 / (100 * (10 : ℝ) ^ 10000)) := by
  exact teil_D_sicherheitskorridor_10000 real_pi_instanz d hd

theorem real_pi_teil_E_archimedische_spirale_hoehensatz (r : ℝ) (hr : r > 0) :
    let r_spirale : ℝ → ℝ := fun φ => r * φ
    let p : ℝ := r_spirale (2 * Real.pi) / 2
    let q : ℝ := r
    let quadrat_seite : ℝ := Real.sqrt (p * q)
    quadrat_seite = r * Real.sqrt Real.pi ∧ quadrat_seite ^ 2 = Real.pi * r ^ 2 := by
  exact teil_E_archimedische_spirale_hoehensatz real_pi_instanz r hr

#print axioms cert_lower_lt_machin_10k
#print axioms machin_lt_cert_upper_10k
#print axioms real_pi_instanz
#print axioms real_pi_teil_C_sicherheitskorridor_761
#print axioms real_pi_teil_D_sicherheitskorridor_10000
#print axioms real_pi_teil_E_archimedische_spirale_hoehensatz

end QuadraturVollbeweis
