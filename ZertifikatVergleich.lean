import Zertifikat
import FestkommaRundung

/-
Teilblock 2: Konkrete Auswertung und Zertifikat-Vergleich (10.020 Nachkommastellen)
Verbindet die bestehende Zertifikat-Schnittstelle (`ZertifikatDaten`), die
parametrisierte Festkomma-Rundung (`FestkommaRundung`) und die exakten
Machin-Schranken (`MachinExakt`), um `meinZertifikat.pi_lower < Real.pi < meinZertifikat.pi_upper`
ohne Stack-Overflow und ohne Entfaltung im Elaborator zu schließen.
-/

namespace ZertifikatVergleich

open QuadraturOhnePi
open MachinExakt
open FestkommaRundung
open ZertifikatDaten

/-- Skalierungskonstante `S = 10^10030` (10 Stellen Puffer jenseits der 10.020 Zertifikatsstellen) -/
def S_val : ℤ := (10 : ℤ) ^ 10030

lemma S_val_pos : 0 < S_val := by
  unfold S_val
  positivity

/-- Isolierte Potenzzerlegung `10^10030 = 10^10020 * 10^10` ohne Entfaltung der 10.030-stelligen Zahl -/
lemma scale_split :
    (10 : ℤ) ^ 10030 = (10 : ℤ) ^ 10020 * (10 : ℤ) ^ 10 := by
  rw [← pow_add]
  norm_num only [Nat.reduceAdd]

/-- Rationale Skalierungsidentität `(num * 10^10) / S_val = num / scale_pi_val`, ohne `num` zu entfalten -/
lemma scaled_cert_div_eq (num : ℤ) :
    ((num * (10 : ℤ) ^ 10 : ℤ) : ℚ) / (S_val : ℚ) =
      (num : ℚ) / (scale_pi_val : ℚ) := by
  have hS : (S_val : ℚ) = ((10 : ℤ) ^ 10020 : ℚ) * ((10 : ℤ) ^ 10 : ℚ) := by
    change (((10 : ℤ) ^ 10030 : ℤ) : ℚ) = _
    rw [scale_split]
    push_cast
    rfl
  have hsc : (scale_pi_val : ℚ) = ((10 : ℤ) ^ 10020 : ℚ) := rfl
  have h10 : ((10 : ℤ) ^ 10 : ℚ) ≠ 0 := by positivity
  rw [hS, hsc]
  push_cast
  field_simp [h10]

/-- Kompakte, bewährte Machin-Parameter:
    - `N1 = 3600` (`7200` Terme für `arctan(1/5)` -> Restglied `< 10^(-10069)`)
    - `N2 = 1058` (`2116` Terme für `arctan(1/239)` -> Restglied `< 10^(-10069)`) -/
def N1_cert : ℕ := 3600
def N2_cert : ℕ := 1058

/-- Isolierter Ganzzahlvergleich (Untergrenze): Kernel-Auswertung über GMP -/
theorem cert_lo_lt_machin_scaled :
    pi_lo_num_val * (10 : ℤ) ^ 10 < piLowerScaledZ S_val N1_cert N2_cert := by
  decide

/-- Isolierter Ganzzahlvergleich (Obergrenze): Kernel-Auswertung über GMP -/
theorem machin_scaled_lt_cert_hi :
    piUpperScaledZ S_val N1_cert N2_cert < pi_hi_num_val * (10 : ℤ) ^ 10 := by
  decide

/-- Verbindung der Ganzzahl-Untergrenze mit `meinZertifikat.pi_lower` -/
theorem cert_lo_lt_piLowerMachin :
    meinZertifikat.pi_lower < piLowerMachin N1_cert N2_cert := by
  have hS_q : (0 : ℚ) < (S_val : ℚ) := by exact_mod_cast S_val_pos
  have h_int : ((pi_lo_num_val * (10 : ℤ) ^ 10 : ℤ) : ℚ) / (S_val : ℚ) <
      (piLowerScaledZ S_val N1_cert N2_cert : ℚ) / (S_val : ℚ) := by
    apply div_lt_div_of_pos_right _ hS_q
    exact_mod_cast cert_lo_lt_machin_scaled
  have h_scale := piLowerScaledZ_le S_val S_val_pos N1_cert N2_cert
  have h_eq : ((pi_lo_num_val * (10 : ℤ) ^ 10 : ℤ) : ℚ) / (S_val : ℚ) =
      meinZertifikat.pi_lower := by
    exact scaled_cert_div_eq pi_lo_num_val
  linarith

/-- Verbindung der Ganzzahl-Obergrenze mit `meinZertifikat.pi_upper` -/
theorem piUpperMachin_lt_cert_hi :
    piUpperMachin N1_cert N2_cert < meinZertifikat.pi_upper := by
  have hS_q : (0 : ℚ) < (S_val : ℚ) := by exact_mod_cast S_val_pos
  have h_int : (piUpperScaledZ S_val N1_cert N2_cert : ℚ) / (S_val : ℚ) <
      ((pi_hi_num_val * (10 : ℤ) ^ 10 : ℤ) : ℚ) / (S_val : ℚ) := by
    apply div_lt_div_of_pos_right _ hS_q
    exact_mod_cast machin_scaled_lt_cert_hi
  have h_scale := piUpperMachin_le_scaledZ S_val S_val_pos N1_cert N2_cert
  have h_eq : ((pi_hi_num_val * (10 : ℤ) ^ 10 : ℤ) : ℚ) / (S_val : ℚ) =
      meinZertifikat.pi_upper := by
    exact scaled_cert_div_eq pi_hi_num_val
  linarith

/-- Haupttheorem von Teilblock 2: `meinZertifikat` schließt `Real.pi` strikt ein -/
theorem real_pi_in_zertifikat_intervall :
    (meinZertifikat.pi_lower : ℝ) < Real.pi ∧ Real.pi < (meinZertifikat.pi_upper : ℝ) := by
  obtain ⟨h_lo_ex, h_hi_ex⟩ := pi_exact_interval_soundness N1_cert N2_cert
  have h_lo_q : (meinZertifikat.pi_lower : ℝ) < (piLowerMachin N1_cert N2_cert : ℝ) := by
    exact_mod_cast cert_lo_lt_piLowerMachin
  have h_hi_q : (piUpperMachin N1_cert N2_cert : ℝ) < (meinZertifikat.pi_upper : ℝ) := by
    exact_mod_cast piUpperMachin_lt_cert_hi
  exact ⟨lt_trans h_lo_q h_lo_ex, lt_trans h_hi_ex h_hi_q⟩

#print axioms scale_split
#print axioms scaled_cert_div_eq
#print axioms cert_lo_lt_machin_scaled
#print axioms machin_scaled_lt_cert_hi
#print axioms cert_lo_lt_piLowerMachin
#print axioms piUpperMachin_lt_cert_hi
#print axioms real_pi_in_zertifikat_intervall

end ZertifikatVergleich
