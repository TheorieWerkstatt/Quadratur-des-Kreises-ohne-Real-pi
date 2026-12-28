import Zertifikat
import FestkommaRundung

/-
Teilblock 2 (Stufe 2a): Isolierte Prüfung der Skalierungsidentität und der
blockweisen Rekursionszerlegung (ohne `decide`-Auswertung).
-/

namespace ZertifikatVergleich

open QuadraturOhnePi
open MachinExakt
open FestkommaRundung
open ZertifikatDaten

def S_val : ℤ := (10 : ℤ) ^ 10030

lemma S_val_pos : 0 < S_val := by
  unfold S_val
  positivity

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
  have h10 : ((10 : ℚ) ^ 10) ≠ 0 := by positivity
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

#check scale_split
#check scaled_cert_div_eq
#check sumLoZ_split
#check sumHiZ_split
#check sumLoZ_eq_multiBlockLoZ
#check sumHiZ_eq_multiBlockHiZ
#check piLowerScaledZ_eq_fast
#check piUpperScaledZ_eq_fast

#print axioms scale_split
#print axioms scaled_cert_div_eq
#print axioms sumLoZ_split
#print axioms sumHiZ_split
#print axioms sumLoZ_eq_multiBlockLoZ
#print axioms sumHiZ_eq_multiBlockHiZ
#print axioms piLowerScaledZ_eq_fast
#print axioms piUpperScaledZ_eq_fast

end ZertifikatVergleich
