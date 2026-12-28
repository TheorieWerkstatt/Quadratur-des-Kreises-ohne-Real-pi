import QuadraturOhnePi
import MachinExakt
import Zertifikat
import ZertifikatVergleich

namespace QuadraturVollbeweis

open QuadraturOhnePi
open MachinExakt
open ZertifikatDaten
open ZertifikatVergleich

-- Wiederverwendung des bereits bewiesenen Zertifikatsvergleichs.
-- Keine zweite Berechnung der 7200/2117 Summanden mit `decide`.
noncomputable def real_pi_instanz : KonstruktivesPi meinZertifikat where
  val := Real.pi
  h_lower := real_pi_in_zertifikat_intervall.1
  h_upper := real_pi_in_zertifikat_intervall.2

theorem real_pi_teil_C_sicherheitskorridor_761
    (d : ℝ) (hd : d ≠ 0) :
    let approx_area : ℝ :=
      d ^ 2 * ((meinZertifikat.prozent_761_rat : ℝ) / 100)
    let true_area : ℝ := Real.pi * (d / 2) ^ 2
    |true_area - approx_area| <
      d ^ 2 * (1 / (100 * (10 : ℝ) ^ 761)) := by
  exact teil_C_sicherheitskorridor_761 real_pi_instanz d hd

theorem real_pi_teil_D_sicherheitskorridor_10000
    (d : ℝ) (hd : d ≠ 0) :
    let approx_area : ℝ :=
      d ^ 2 * ((meinZertifikat.prozent_10k_rat : ℝ) / 100)
    let true_area : ℝ := Real.pi * (d / 2) ^ 2
    |true_area - approx_area| <
      d ^ 2 * (1 / (100 * (10 : ℝ) ^ 10000)) := by
  exact teil_D_sicherheitskorridor_10000 real_pi_instanz d hd

theorem real_pi_teil_E_archimedische_spirale_hoehensatz
    (r : ℝ) (hr : r > 0) :
    let r_spirale : ℝ → ℝ := fun φ => r * φ
    let p : ℝ := r_spirale (2 * Real.pi) / 2
    let q : ℝ := r
    let quadrat_seite : ℝ := Real.sqrt (p * q)
    quadrat_seite = r * Real.sqrt Real.pi ∧
      quadrat_seite ^ 2 = Real.pi * r ^ 2 := by
  exact teil_E_archimedische_spirale_hoehensatz real_pi_instanz r hr

#print axioms real_pi_instanz
#print axioms real_pi_teil_C_sicherheitskorridor_761
#print axioms real_pi_teil_D_sicherheitskorridor_10000
#print axioms real_pi_teil_E_archimedische_spirale_hoehensatz

end QuadraturVollbeweis
