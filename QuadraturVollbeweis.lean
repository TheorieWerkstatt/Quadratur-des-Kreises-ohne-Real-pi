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

/-- Schwanzrekursive Auswertung der Machin-Partialsumme -/
def arctanInvSumTail (m : ℕ) : ℕ → ℚ → ℚ
  | 0, acc => acc
  | k + 1, acc =>
      arctanInvSumTail m k
        (acc + ((-1 : ℚ) ^ k) / (((2 * k + 1 : ℕ) : ℚ) * ((m : ℚ) ^ (2 * k + 1))))

lemma arctanInvSumTail_eq (m K : ℕ) (acc : ℚ) :
    arctanInvSumTail m K acc = acc + arctanInvPartialSum m K := by
  induction K generalizing acc with
  | zero =>
    simp [arctanInvSumTail, arctanInvPartialSum]
  | succ K ih =>
    simp only [arctanInvSumTail, arctanInvPartialSum, sum_range_succ]
    rw [ih]
    ring

lemma arctanInvPartialSum_eq_tail (m K : ℕ) :
    arctanInvPartialSum m K = arctanInvSumTail m K 0 := by
  rw [arctanInvSumTail_eq, zero_add]

example :
    arctanInvSumTail 5 10 0 =
      arctanInvPartialSum 5 10 := by
  exact (arctanInvPartialSum_eq_tail 5 10).symm

def piLowerFast (N1 N2 : ℕ) : ℚ :=
  16 * arctanInvSumTail 5 (2 * N1) 0 - 4 * arctanInvSumTail 239 (2 * N2 + 1) 0

def piUpperFast (N1 N2 : ℕ) : ℚ :=
  16 * arctanInvSumTail 5 (2 * N1 + 1) 0 - 4 * arctanInvSumTail 239 (2 * N2) 0

lemma piLowerMachin_eq_fast (N1 N2 : ℕ) :
    piLowerMachin N1 N2 = piLowerFast N1 N2 := by
  simp only [piLowerMachin, piLowerFast, arctanInvLower, arctanInvUpper,
    arctanInvPartialSum_eq_tail]

lemma piUpperMachin_eq_fast (N1 N2 : ℕ) :
    piUpperMachin N1 N2 = piUpperFast N1 N2 := by
  simp only [piUpperMachin, piUpperFast, arctanInvLower, arctanInvUpper,
    arctanInvPartialSum_eq_tail]

lemma cert_lower_lt_machin_10k_rat :
    meinZertifikat.pi_lower < piLowerMachin 3600 1058 := by
  rw [piLowerMachin_eq_fast]
  decide

lemma machin_lt_cert_upper_10k_rat :
    piUpperMachin 3600 1058 < meinZertifikat.pi_upper := by
  rw [piUpperMachin_eq_fast]
  decide

lemma cert_lower_lt_machin_10k :
    (piLowerMachin 3600 1058 : ℝ) > (meinZertifikat.pi_lower : ℝ) := by
  exact_mod_cast cert_lower_lt_machin_10k_rat

lemma machin_lt_cert_upper_10k :
    (meinZertifikat.pi_upper : ℝ) > (piUpperMachin 3600 1058 : ℝ) := by
  exact_mod_cast machin_lt_cert_upper_10k_rat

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
