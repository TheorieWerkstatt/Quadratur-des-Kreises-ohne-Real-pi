import Zertifikat
import FestkommaRundung

/-
Teilblock 2 (Kontrollierter Test): Vollständige Auswertung und Zertifikat-Vergleich (10.020 Stellen).
Verbindet die bestehende Zertifikat-Schnittstelle (`ZertifikatDaten`), die
parametrisierte Festkomma-Rundung (`FestkommaRundung`) und die exakten
Machin-Schranken (`MachinExakt`), um `meinZertifikat.pi_lower < Real.pi < meinZertifikat.pi_upper`
zu schließen.
-/

namespace ZertifikatVergleich

open QuadraturOhnePi
open MachinExakt
open FestkommaRundung
open ZertifikatDaten

def S_val : ℤ := (10 : ℤ) ^ 10030

lemma S_val_pos : 0 < S_val := by
  unfold S_val
  exact pow_pos (by norm_num) 10030

lemma scale_split :
    (10 : ℤ) ^ 10030 = (10 : ℤ) ^ 10020 * (10 : ℤ) ^ 10 := by
  rw [← pow_add]

lemma scaled_cert_div_eq (num : ℤ) :
    ((num * (10 : ℤ) ^ 10 : ℤ) : ℚ) / (S_val : ℚ) =
      (num : ℚ) / (scale_pi_val : ℚ) := by
  have hS : (S_val : ℚ) = ((10 : ℤ) ^ 10020 : ℚ) * ((10 : ℤ) ^ 10 : ℚ) := by
    change (((10 : ℤ) ^ 10030 : ℤ) : ℚ) = _
    rw [scale_split]
    push_cast
    rfl
  have hsc : (scale_pi_val : ℚ) = ((10 : ℤ) ^ 10020 : ℚ) := by
    unfold scale_pi_val
    push_cast
    rfl
  have h10 : ((10 : ℚ) ^ 10) ≠ 0 := pow_ne_zero 10 (by norm_num)
  rw [hS, hsc]
  push_cast
  exact mul_div_mul_right (num : ℚ) ((10 : ℚ) ^ 10020) h10

def blockLoZ (S : ℤ) (m offset : ℕ) : ℕ → ℤ → ℤ
  | 0, acc => acc
  | k + 1, acc => blockLoZ S m offset k (acc + termLoZ S m (offset + k))

def blockHiZ (S : ℤ) (m offset : ℕ) : ℕ → ℤ → ℤ
  | 0, acc => acc
  | k + 1, acc => blockHiZ S m offset k (acc + termHiZ S m (offset + k))

lemma sumLoZ_split (S : ℤ) (m a b : ℕ) (acc : ℤ) :
    sumLoZ S m (a + b) acc = sumLoZ S m a (blockLoZ S m a b acc) := by
  induction b generalizing acc with
  | zero => simp [blockLoZ]
  | succ b ih =>
    rw [Nat.add_succ]
    simp only [sumLoZ, blockLoZ]
    exact ih (acc + termLoZ S m (a + b))

lemma sumHiZ_split (S : ℤ) (m a b : ℕ) (acc : ℤ) :
    sumHiZ S m (a + b) acc = sumHiZ S m a (blockHiZ S m a b acc) := by
  induction b generalizing acc with
  | zero => simp [blockHiZ]
  | succ b ih =>
    rw [Nat.add_succ]
    simp only [sumHiZ, blockHiZ]
    exact ih (acc + termHiZ S m (a + b))

def multiBlockLoZ (S : ℤ) (m step : ℕ) : ℕ → ℤ → ℤ
  | 0, acc => acc
  | n + 1, acc => multiBlockLoZ S m step n (blockLoZ S m (n * step) step acc)

def multiBlockHiZ (S : ℤ) (m step : ℕ) : ℕ → ℤ → ℤ
  | 0, acc => acc
  | n + 1, acc => multiBlockHiZ S m step n (blockHiZ S m (n * step) step acc)

lemma sumLoZ_eq_multiBlockLoZ (S : ℤ) (m step n : ℕ) (acc : ℤ) :
    sumLoZ S m (n * step) acc = multiBlockLoZ S m step n acc := by
  induction n generalizing acc with
  | zero => simp [sumLoZ, multiBlockLoZ]
  | succ n ih =>
    have hstep : (n + 1) * step = n * step + step := Nat.succ_mul n step
    rw [hstep, sumLoZ_split]
    simp only [multiBlockLoZ]
    exact ih (blockLoZ S m (n * step) step acc)

lemma sumHiZ_eq_multiBlockHiZ (S : ℤ) (m step n : ℕ) (acc : ℤ) :
    sumHiZ S m (n * step) acc = multiBlockHiZ S m step n acc := by
  induction n generalizing acc with
  | zero => simp [sumHiZ, multiBlockHiZ]
  | succ n ih =>
    have hstep : (n + 1) * step = n * step + step := Nat.succ_mul n step
    rw [hstep, sumHiZ_split]
    simp only [multiBlockHiZ]
    exact ih (blockHiZ S m (n * step) step acc)

def N1_cert : ℕ := 3600
def N2_cert : ℕ := 1058

def piLowerFastZ : ℤ :=
  16 * multiBlockLoZ S_val 5 100 72 0 -
    4 * multiBlockHiZ S_val 239 100 21 (blockHiZ S_val 239 2100 17 0)

def piUpperFastZ : ℤ :=
  16 * multiBlockHiZ S_val 5 100 72 (blockHiZ S_val 5 7200 1 0) -
    4 * multiBlockLoZ S_val 239 100 21 (blockLoZ S_val 239 2100 16 0)

lemma piLowerScaledZ_eq_fast :
    piLowerScaledZ S_val N1_cert N2_cert = piLowerFastZ := by
  unfold piLowerScaledZ piLowerFastZ N1_cert N2_cert
  have h1 : sumLoZ S_val 5 (2 * 3600) 0 = multiBlockLoZ S_val 5 100 72 0 := by
    rw [show 2 * 3600 = 72 * 100 from rfl]
    exact sumLoZ_eq_multiBlockLoZ S_val 5 100 72 0
  have h2 : sumHiZ S_val 239 (2 * 1058 + 1) 0 =
      multiBlockHiZ S_val 239 100 21 (blockHiZ S_val 239 2100 17 0) := by
    rw [show 2 * 1058 + 1 = 21 * 100 + 17 from rfl, sumHiZ_split]
    exact sumHiZ_eq_multiBlockHiZ S_val 239 100 21 (blockHiZ S_val 239 2100 17 0)
  rw [h1, h2]

lemma piUpperScaledZ_eq_fast :
    piUpperScaledZ S_val N1_cert N2_cert = piUpperFastZ := by
  unfold piUpperScaledZ piUpperFastZ N1_cert N2_cert
  have h1 : sumHiZ S_val 5 (2 * 3600 + 1) 0 =
      multiBlockHiZ S_val 5 100 72 (blockHiZ S_val 5 7200 1 0) := by
    rw [show 2 * 3600 + 1 = 72 * 100 + 1 from rfl, sumHiZ_split]
    exact sumHiZ_eq_multiBlockHiZ S_val 5 100 72 (blockHiZ S_val 5 7200 1 0)
  have h2 : sumLoZ S_val 239 (2 * 1058) 0 =
      multiBlockLoZ S_val 239 100 21 (blockLoZ S_val 239 2100 16 0) := by
    rw [show 2 * 1058 = 21 * 100 + 16 from rfl, sumLoZ_split]
    exact sumLoZ_eq_multiBlockLoZ S_val 239 100 21 (blockLoZ S_val 239 2100 16 0)
  rw [h1, h2]

/-- Kontrollierte Kernel-Auswertung der Untergrenze (`maxRecDepth 4096`) -/
set_option maxRecDepth 4096 in
theorem cert_lo_lt_machin_fast :
    pi_lo_num_val * (10 : ℤ) ^ 10 < piLowerFastZ := by
  decide

/-- Kontrollierte Kernel-Auswertung der Obergrenze (`maxRecDepth 4096`) -/
set_option maxRecDepth 4096 in
theorem machin_fast_lt_cert_hi :
    piUpperFastZ < pi_hi_num_val * (10 : ℤ) ^ 10 := by
  decide

theorem cert_lo_lt_machin_scaled :
    pi_lo_num_val * (10 : ℤ) ^ 10 < piLowerScaledZ S_val N1_cert N2_cert := by
  rw [piLowerScaledZ_eq_fast]
  exact cert_lo_lt_machin_fast

theorem machin_scaled_lt_cert_hi :
    piUpperScaledZ S_val N1_cert N2_cert < pi_hi_num_val * (10 : ℤ) ^ 10 := by
  rw [piUpperScaledZ_eq_fast]
  exact machin_fast_lt_cert_hi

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
    unfold meinZertifikat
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
    unfold meinZertifikat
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

#check cert_lo_lt_machin_fast
#check machin_fast_lt_cert_hi
#check cert_lo_lt_machin_scaled
#check machin_scaled_lt_cert_hi
#check cert_lo_lt_piLowerMachin
#check piUpperMachin_lt_cert_hi
#check real_pi_in_zertifikat_intervall

#print axioms cert_lo_lt_machin_fast
#print axioms machin_fast_lt_cert_hi
#print axioms cert_lo_lt_machin_scaled
#print axioms machin_scaled_lt_cert_hi
#print axioms cert_lo_lt_piLowerMachin
#print axioms piUpperMachin_lt_cert_hi
#print axioms real_pi_in_zertifikat_intervall

end ZertifikatVergleich
