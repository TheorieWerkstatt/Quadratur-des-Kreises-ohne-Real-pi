import MachinExakt

/-
Teilblock 1: Exakte Festkomma-Rundung für Machin-Partialsummen
Beweist ohne Fließkomma-Ungenauigkeit, dass die skalierte Ganzzahl-Summation
(`SCALE = 10^10030`) die exakten rationalen Machin-Schranken garantiert einschließt.
-/

set_option exponentiation.threshold 20000
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace FestkommaRundung

open MachinExakt
open Finset

def SCALE : ℤ := 10 ^ 10030

lemma scale_pos : (0 : ℤ) < SCALE := by
  dsimp [SCALE]
  positivity

lemma scale_rat_pos : (0 : ℚ) < (SCALE : ℚ) := by
  exact_mod_cast scale_pos

/-- Elementare Obergrenze für aufgerundete Ganzzahldivision -/
lemma le_ceil_ediv_mul (a d : ℤ) (hd : 0 < d) :
    a ≤ ((a + d - 1) / d) * d := by
  have hmod_lt : (a + d - 1) % d < d := Int.emod_lt_of_pos (a + d - 1) hd
  have hdiv_mod : d * ((a + d - 1) / d) + (a + d - 1) % d = a + d - 1 :=
    Int.ediv_add_emod (a + d - 1) d
  have hmul : d * ((a + d - 1) / d) = ((a + d - 1) / d) * d := by
    ring
  rw [hmul] at hdiv_mod
  omega

def termRat (m k : ℕ) : ℚ :=
  ((-1 : ℚ) ^ k) / (((2 * k + 1 : ℕ) : ℚ) * ((m : ℚ) ^ (2 * k + 1)))

def termLoZ (m k : ℕ) : ℤ :=
  let den : ℤ := ((2 * k + 1 : ℕ) : ℤ) * ((m : ℤ) ^ (2 * k + 1))
  if k % 2 = 0 then
    SCALE / den
  else
    -((SCALE + den - 1) / den)

def termHiZ (m k : ℕ) : ℤ :=
  let den : ℤ := ((2 * k + 1 : ℕ) : ℤ) * ((m : ℤ) ^ (2 * k + 1))
  if k % 2 = 0 then
    (SCALE + den - 1) / den
  else
    -(SCALE / den)

lemma termLoZ_le_termRat (m : ℕ) (hm : m > 0) (k : ℕ) :
    (termLoZ m k : ℚ) / (SCALE : ℚ) ≤ termRat m k := by
  have hden_pos_z : (0 : ℤ) < ((2 * k + 1 : ℕ) : ℤ) * ((m : ℤ) ^ (2 * k + 1)) := by
    have h1 : (0 : ℤ) < ((2 * k + 1 : ℕ) : ℤ) := by exact_mod_cast (Nat.succ_pos (2 * k))
    have h2 : (0 : ℤ) < (m : ℤ) ^ (2 * k + 1) := pow_pos (by exact_mod_cast hm) (2 * k + 1)
    exact mul_pos h1 h2
  have hden_pos_q : (0 : ℚ) < (((2 * k + 1 : ℕ) : ℚ) * ((m : ℚ) ^ (2 * k + 1))) := by
    exact_mod_cast hden_pos_z
  have hS : (0 : ℚ) < (SCALE : ℚ) := scale_rat_pos
  dsimp [termLoZ, termRat]
  split_ifs with hk
  · have hsign : (-1 : ℚ) ^ k = 1 := Even.neg_one_pow (Nat.even_iff.mpr hk)
    rw [hsign, div_le_div_iff₀ hS hden_pos_q, one_mul]
    have hdiv : (SCALE / (((2 * k + 1 : ℕ) : ℤ) * ((m : ℤ) ^ (2 * k + 1)))) *
        (((2 * k + 1 : ℕ) : ℤ) * ((m : ℤ) ^ (2 * k + 1))) ≤ SCALE :=
      Int.ediv_mul_le SCALE (ne_of_gt hden_pos_z)
    exact_mod_cast hdiv
  · have hodd : Odd k := Nat.odd_iff.mpr (by omega)
    have hsign : (-1 : ℚ) ^ k = -1 := Odd.neg_one_pow hodd
    rw [hsign, div_le_div_iff₀ hS hden_pos_q]
    push_cast
    have hle : SCALE ≤ ((SCALE + (((2 * k + 1 : ℕ) : ℤ) * ((m : ℤ) ^ (2 * k + 1))) - 1) /
        (((2 * k + 1 : ℕ) : ℤ) * ((m : ℤ) ^ (2 * k + 1)))) *
        (((2 * k + 1 : ℕ) : ℤ) * ((m : ℤ) ^ (2 * k + 1))) :=
      le_ceil_ediv_mul SCALE _ hden_pos_z
    have hle_q : (SCALE : ℚ) ≤ (((SCALE + (((2 * k + 1 : ℕ) : ℤ) * ((m : ℤ) ^ (2 * k + 1))) - 1) /
        (((2 * k + 1 : ℕ) : ℤ) * ((m : ℤ) ^ (2 * k + 1)))) : ℚ) *
        (((2 * k + 1 : ℕ) : ℚ) * ((m : ℚ) ^ (2 * k + 1))) := by
      exact_mod_cast hle
    linarith

lemma termRat_le_termHiZ (m : ℕ) (hm : m > 0) (k : ℕ) :
    termRat m k ≤ (termHiZ m k : ℚ) / (SCALE : ℚ) := by
  have hden_pos_z : (0 : ℤ) < ((2 * k + 1 : ℕ) : ℤ) * ((m : ℤ) ^ (2 * k + 1)) := by
    have h1 : (0 : ℤ) < ((2 * k + 1 : ℕ) : ℤ) := by exact_mod_cast (Nat.succ_pos (2 * k))
    have h2 : (0 : ℤ) < (m : ℤ) ^ (2 * k + 1) := pow_pos (by exact_mod_cast hm) (2 * k + 1)
    exact mul_pos h1 h2
  have hden_pos_q : (0 : ℚ) < (((2 * k + 1 : ℕ) : ℚ) * ((m : ℚ) ^ (2 * k + 1))) := by
    exact_mod_cast hden_pos_z
  have hS : (0 : ℚ) < (SCALE : ℚ) := scale_rat_pos
  dsimp [termHiZ, termRat]
  split_ifs with hk
  · have hsign : (-1 : ℚ) ^ k = 1 := Even.neg_one_pow (Nat.even_iff.mpr hk)
    rw [hsign, div_le_div_iff₀ hden_pos_q hS, one_mul]
    have hle : SCALE ≤ ((SCALE + (((2 * k + 1 : ℕ) : ℤ) * ((m : ℤ) ^ (2 * k + 1))) - 1) /
        (((2 * k + 1 : ℕ) : ℤ) * ((m : ℤ) ^ (2 * k + 1)))) *
        (((2 * k + 1 : ℕ) : ℤ) * ((m : ℤ) ^ (2 * k + 1))) :=
      le_ceil_ediv_mul SCALE _ hden_pos_z
    exact_mod_cast hle
  · have hodd : Odd k := Nat.odd_iff.mpr (by omega)
    have hsign : (-1 : ℚ) ^ k = -1 := Odd.neg_one_pow hodd
    rw [hsign, div_le_div_iff₀ hden_pos_q hS]
    push_cast
    have hdiv : (SCALE / (((2 * k + 1 : ℕ) : ℤ) * ((m : ℤ) ^ (2 * k + 1)))) *
        (((2 * k + 1 : ℕ) : ℤ) * ((m : ℤ) ^ (2 * k + 1))) ≤ SCALE :=
      Int.ediv_mul_le SCALE (ne_of_gt hden_pos_z)
    have hdiv_q : ((SCALE / (((2 * k + 1 : ℕ) : ℤ) * ((m : ℤ) ^ (2 * k + 1)))) : ℚ) *
        (((2 * k + 1 : ℕ) : ℚ) * ((m : ℚ) ^ (2 * k + 1))) ≤ (SCALE : ℚ) := by
      exact_mod_cast hdiv
    linarith

def sumLoZ (m : ℕ) : ℕ → ℤ → ℤ
  | 0, acc => acc
  | k + 1, acc => sumLoZ m k (acc + termLoZ m k)

def sumHiZ (m : ℕ) : ℕ → ℤ → ℤ
  | 0, acc => acc
  | k + 1, acc => sumHiZ m k (acc + termHiZ m k)

lemma sumLoZ_le_partialSum (m : ℕ) (hm : m > 0) (K : ℕ) (acc : ℤ) :
    (sumLoZ m K acc : ℚ) / (SCALE : ℚ) ≤ (acc : ℚ) / (SCALE : ℚ) + arctanInvPartialSum m K := by
  induction K generalizing acc with
  | zero =>
    simp [sumLoZ, arctanInvPartialSum]
  | succ K ih =>
    simp only [sumLoZ]
    have hstep := ih (acc + termLoZ m K)
    have hterm := termLoZ_le_termRat m hm K
    have hadd : ((acc + termLoZ m K : ℤ) : ℚ) / (SCALE : ℚ) =
        (acc : ℚ) / (SCALE : ℚ) + (termLoZ m K : ℚ) / (SCALE : ℚ) := by
      push_cast
      ring
    have hsum : arctanInvPartialSum m (K + 1) = arctanInvPartialSum m K + termRat m K := by
      dsimp [arctanInvPartialSum, termRat]
      rw [sum_range_succ]
    rw [hadd] at hstep
    rw [hsum]
    linarith

lemma partialSum_le_sumHiZ (m : ℕ) (hm : m > 0) (K : ℕ) (acc : ℤ) :
    (acc : ℚ) / (SCALE : ℚ) + arctanInvPartialSum m K ≤ (sumHiZ m K acc : ℚ) / (SCALE : ℚ) := by
  induction K generalizing acc with
  | zero =>
    simp [sumHiZ, arctanInvPartialSum]
  | succ K ih =>
    simp only [sumHiZ]
    have hstep := ih (acc + termHiZ m K)
    have hterm := termRat_le_termHiZ m hm K
    have hadd : ((acc + termHiZ m K : ℤ) : ℚ) / (SCALE : ℚ) =
        (acc : ℚ) / (SCALE : ℚ) + (termHiZ m K : ℚ) / (SCALE : ℚ) := by
      push_cast
      ring
    have hsum : arctanInvPartialSum m (K + 1) = arctanInvPartialSum m K + termRat m K := by
      dsimp [arctanInvPartialSum, termRat]
      rw [sum_range_succ]
    rw [hadd] at hstep
    rw [hsum]
    linarith

def piLowerScaledZ (N1 N2 : ℕ) : ℤ :=
  16 * sumLoZ 5 (2 * N1) 0 - 4 * sumHiZ 239 (2 * N2 + 1) 0

def piUpperScaledZ (N1 N2 : ℕ) : ℤ :=
  16 * sumHiZ 5 (2 * N1 + 1) 0 - 4 * sumLoZ 239 (2 * N2) 0

lemma piLowerScaledZ_le (N1 N2 : ℕ) :
    (piLowerScaledZ N1 N2 : ℚ) / (SCALE : ℚ) ≤ piLowerMachin N1 N2 := by
  have h1 := sumLoZ_le_partialSum 5 (by decide) (2 * N1) 0
  have h2 := partialSum_le_sumHiZ 239 (by decide) (2 * N2 + 1) 0
  simp only [Int.cast_zero, zero_div, zero_add] at h1 h2
  dsimp [piLowerScaledZ, piLowerMachin, arctanInvLower, arctanInvUpper]
  push_cast
  linarith

lemma piUpperMachin_le_scaledZ (N1 N2 : ℕ) :
    piUpperMachin N1 N2 ≤ (piUpperScaledZ N1 N2 : ℚ) / (SCALE : ℚ) := by
  have h1 := partialSum_le_sumHiZ 5 (by decide) (2 * N1 + 1) 0
  have h2 := sumLoZ_le_partialSum 239 (by decide) (2 * N2) 0
  simp only [Int.cast_zero, zero_div, zero_add] at h1 h2
  dsimp [piUpperScaledZ, piUpperMachin, arctanInvLower, arctanInvUpper]
  push_cast
  linarith

#print axioms le_ceil_ediv_mul
#print axioms termLoZ_le_termRat
#print axioms termRat_le_termHiZ
#print axioms sumLoZ_le_partialSum
#print axioms partialSum_le_sumHiZ
#print axioms piLowerScaledZ_le
#print axioms piUpperMachin_le_scaledZ

end FestkommaRundung
