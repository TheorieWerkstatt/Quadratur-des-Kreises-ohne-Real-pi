import MachinExakt

/-
Teilblock 1: Exakte Festkomma-Rundung für Machin-Partialsummen
Beweist für eine beliebige positive Ganzzahl-Skalierung `S > 0` (ohne Entfaltung
von `10^10030` im Elaborator!), dass die skalierte Ganzzahl-Summation die exakten
rationalen Machin-Schranken garantiert einschließt.
-/

namespace FestkommaRundung

open MachinExakt
open Finset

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

/-- Hilfslemma für die lineare Bruchkombination der Machin-Schranken -/
lemma scaled_comb_div (a b : ℤ) (s : ℚ) :
    ((16 * a - 4 * b : ℤ) : ℚ) / s = 16 * ((a : ℚ) / s) - 4 * ((b : ℚ) / s) := by
  push_cast
  ring

def termRat (m k : ℕ) : ℚ :=
  ((-1 : ℚ) ^ k) / (((2 * k + 1 : ℕ) : ℚ) * ((m : ℚ) ^ (2 * k + 1)))

def termLoZ (S : ℤ) (m k : ℕ) : ℤ :=
  let den : ℤ := ((2 * k + 1 : ℕ) : ℤ) * ((m : ℤ) ^ (2 * k + 1))
  if k % 2 = 0 then
    S / den
  else
    -((S + den - 1) / den)

def termHiZ (S : ℤ) (m k : ℕ) : ℤ :=
  let den : ℤ := ((2 * k + 1 : ℕ) : ℤ) * ((m : ℤ) ^ (2 * k + 1))
  if k % 2 = 0 then
    (S + den - 1) / den
  else
    -(S / den)

lemma termLoZ_le_termRat (S : ℤ) (hS_pos : 0 < S) (m : ℕ) (hm : m > 0) (k : ℕ) :
    (termLoZ S m k : ℚ) / (S : ℚ) ≤ termRat m k := by
  let den : ℤ := ((2 * k + 1 : ℕ) : ℤ) * ((m : ℤ) ^ (2 * k + 1))
  have hden_pos_z : (0 : ℤ) < den := by
    dsimp [den]
    have h1 : (0 : ℤ) < ((2 * k + 1 : ℕ) : ℤ) := by exact_mod_cast (Nat.succ_pos (2 * k))
    have h2 : (0 : ℤ) < (m : ℤ) ^ (2 * k + 1) := pow_pos (by exact_mod_cast hm) (2 * k + 1)
    exact mul_pos h1 h2
  have hden_pos_q : (0 : ℚ) < (den : ℚ) := by
    exact_mod_cast hden_pos_z
  have hS : (0 : ℚ) < (S : ℚ) := by exact_mod_cast hS_pos
  have hden_cast : (den : ℚ) = ((2 * k + 1 : ℕ) : ℚ) * ((m : ℚ) ^ (2 * k + 1)) := by
    dsimp [den]
    push_cast
    ring
  dsimp [termLoZ, termRat]
  change (if k % 2 = 0 then S / den else -((S + den - 1) / den) : ℤ) / (S : ℚ) ≤
    ((-1 : ℚ) ^ k) / (((2 * k + 1 : ℕ) : ℚ) * ((m : ℚ) ^ (2 * k + 1)))
  rw [← hden_cast]
  split_ifs with hk
  · have hsign : (-1 : ℚ) ^ k = 1 := Even.neg_one_pow (Nat.even_iff.mpr hk)
    rw [hsign, div_le_div_iff₀ hS hden_pos_q, one_mul]
    have hdiv : (S / den) * den ≤ S := Int.ediv_mul_le S (ne_of_gt hden_pos_z)
    have hdiv_q : (((S / den : ℤ) : ℚ) * (den : ℚ)) ≤ (S : ℚ) := by
      exact_mod_cast hdiv
    exact hdiv_q
  · have hodd : Odd k := Nat.odd_iff.mpr (by omega)
    have hsign : (-1 : ℚ) ^ k = -1 := Odd.neg_one_pow hodd
    rw [hsign, div_le_div_iff₀ hS hden_pos_q]
    push_cast
    have hle : S ≤ ((S + den - 1) / den) * den := le_ceil_ediv_mul S den hden_pos_z
    have hle_q : (S : ℚ) ≤ (((S + den - 1) / den : ℤ) : ℚ) * (den : ℚ) := by
      exact_mod_cast hle
    linarith

lemma termRat_le_termHiZ (S : ℤ) (hS_pos : 0 < S) (m : ℕ) (hm : m > 0) (k : ℕ) :
    termRat m k ≤ (termHiZ S m k : ℚ) / (S : ℚ) := by
  let den : ℤ := ((2 * k + 1 : ℕ) : ℤ) * ((m : ℤ) ^ (2 * k + 1))
  have hden_pos_z : (0 : ℤ) < den := by
    dsimp [den]
    have h1 : (0 : ℤ) < ((2 * k + 1 : ℕ) : ℤ) := by exact_mod_cast (Nat.succ_pos (2 * k))
    have h2 : (0 : ℤ) < (m : ℤ) ^ (2 * k + 1) := pow_pos (by exact_mod_cast hm) (2 * k + 1)
    exact mul_pos h1 h2
  have hden_pos_q : (0 : ℚ) < (den : ℚ) := by
    exact_mod_cast hden_pos_z
  have hS : (0 : ℚ) < (S : ℚ) := by exact_mod_cast hS_pos
  have hden_cast : (den : ℚ) = ((2 * k + 1 : ℕ) : ℚ) * ((m : ℚ) ^ (2 * k + 1)) := by
    dsimp [den]
    push_cast
    ring
  dsimp [termHiZ, termRat]
  change ((-1 : ℚ) ^ k) / (((2 * k + 1 : ℕ) : ℚ) * ((m : ℚ) ^ (2 * k + 1))) ≤
    (if k % 2 = 0 then (S + den - 1) / den else -(S / den) : ℤ) / (S : ℚ)
  rw [← hden_cast]
  split_ifs with hk
  · have hsign : (-1 : ℚ) ^ k = 1 := Even.neg_one_pow (Nat.even_iff.mpr hk)
    rw [hsign, div_le_div_iff₀ hden_pos_q hS, one_mul]
    have hle : S ≤ ((S + den - 1) / den) * den := le_ceil_ediv_mul S den hden_pos_z
    have hle_q : (S : ℚ) ≤ (((S + den - 1) / den : ℤ) : ℚ) * (den : ℚ) := by
      exact_mod_cast hle
    exact hle_q
  · have hodd : Odd k := Nat.odd_iff.mpr (by omega)
    have hsign : (-1 : ℚ) ^ k = -1 := Odd.neg_one_pow hodd
    rw [hsign, div_le_div_iff₀ hden_pos_q hS]
    push_cast
    have hdiv : (S / den) * den ≤ S := Int.ediv_mul_le S (ne_of_gt hden_pos_z)
    have hdiv_q : (((S / den : ℤ) : ℚ) * (den : ℚ)) ≤ (S : ℚ) := by
      exact_mod_cast hdiv
    linarith

def sumLoZ (S : ℤ) (m : ℕ) : ℕ → ℤ → ℤ
  | 0, acc => acc
  | k + 1, acc => sumLoZ S m k (acc + termLoZ S m k)

def sumHiZ (S : ℤ) (m : ℕ) : ℕ → ℤ → ℤ
  | 0, acc => acc
  | k + 1, acc => sumHiZ S m k (acc + termHiZ S m k)

lemma sumLoZ_le_partialSum (S : ℤ) (hS_pos : 0 < S) (m : ℕ) (hm : m > 0) (K : ℕ) (acc : ℤ) :
    (sumLoZ S m K acc : ℚ) / (S : ℚ) ≤ (acc : ℚ) / (S : ℚ) + arctanInvPartialSum m K := by
  induction K generalizing acc with
  | zero =>
    simp [sumLoZ, arctanInvPartialSum]
  | succ K ih =>
    simp only [sumLoZ]
    have hstep := ih (acc + termLoZ S m K)
    have hterm := termLoZ_le_termRat S hS_pos m hm K
    have hadd : ((acc + termLoZ S m K : ℤ) : ℚ) / (S : ℚ) =
        (acc : ℚ) / (S : ℚ) + (termLoZ S m K : ℚ) / (S : ℚ) := by
      push_cast
      ring
    have hsum : arctanInvPartialSum m (K + 1) = arctanInvPartialSum m K + termRat m K := by
      dsimp [arctanInvPartialSum, termRat]
      rw [sum_range_succ]
    rw [hadd] at hstep
    rw [hsum]
    linarith

lemma partialSum_le_sumHiZ (S : ℤ) (hS_pos : 0 < S) (m : ℕ) (hm : m > 0) (K : ℕ) (acc : ℤ) :
    (acc : ℚ) / (S : ℚ) + arctanInvPartialSum m K ≤ (sumHiZ S m K acc : ℚ) / (S : ℚ) := by
  induction K generalizing acc with
  | zero =>
    simp [sumHiZ, arctanInvPartialSum]
  | succ K ih =>
    simp only [sumHiZ]
    have hstep := ih (acc + termHiZ S m K)
    have hterm := termRat_le_termHiZ S hS_pos m hm K
    have hadd : ((acc + termHiZ S m K : ℤ) : ℚ) / (S : ℚ) =
        (acc : ℚ) / (S : ℚ) + (termHiZ S m K : ℚ) / (S : ℚ) := by
      push_cast
      ring
    have hsum : arctanInvPartialSum m (K + 1) = arctanInvPartialSum m K + termRat m K := by
      dsimp [arctanInvPartialSum, termRat]
      rw [sum_range_succ]
    rw [hadd] at hstep
    rw [hsum]
    linarith

def piLowerScaledZ (S : ℤ) (N1 N2 : ℕ) : ℤ :=
  16 * sumLoZ S 5 (2 * N1) 0 - 4 * sumHiZ S 239 (2 * N2 + 1) 0

def piUpperScaledZ (S : ℤ) (N1 N2 : ℕ) : ℤ :=
  16 * sumHiZ S 5 (2 * N1 + 1) 0 - 4 * sumLoZ S 239 (2 * N2) 0

lemma piLowerScaledZ_le (S : ℤ) (hS_pos : 0 < S) (N1 N2 : ℕ) :
    (piLowerScaledZ S N1 N2 : ℚ) / (S : ℚ) ≤ piLowerMachin N1 N2 := by
  have h1 := sumLoZ_le_partialSum S hS_pos 5 (by decide) (2 * N1) 0
  have h2 := partialSum_le_sumHiZ S hS_pos 239 (by decide) (2 * N2 + 1) 0
  simp only [Int.cast_zero, zero_div, zero_add] at h1 h2
  unfold piLowerScaledZ piLowerMachin
  rw [scaled_comb_div]
  dsimp [arctanInvLower, arctanInvUpper]
  linarith [h1, h2]

lemma piUpperMachin_le_scaledZ (S : ℤ) (hS_pos : 0 < S) (N1 N2 : ℕ) :
    piUpperMachin N1 N2 ≤ (piUpperScaledZ S N1 N2 : ℚ) / (S : ℚ) := by
  have h1 := partialSum_le_sumHiZ S hS_pos 5 (by decide) (2 * N1 + 1) 0
  have h2 := sumLoZ_le_partialSum S hS_pos 239 (by decide) (2 * N2) 0
  simp only [Int.cast_zero, zero_div, zero_add] at h1 h2
  unfold piUpperScaledZ piUpperMachin
  rw [scaled_comb_div]
  dsimp [arctanInvLower, arctanInvUpper]
  linarith [h1, h2]

#print axioms le_ceil_ediv_mul
#print axioms scaled_comb_div
#print axioms termLoZ_le_termRat
#print axioms termRat_le_termHiZ
#print axioms sumLoZ_le_partialSum
#print axioms partialSum_le_sumHiZ
#print axioms piLowerScaledZ_le
#print axioms piUpperMachin_le_scaledZ

end FestkommaRundung
