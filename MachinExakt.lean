import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

/-
MachinExakt.lean

Exakte analytische Schranken fuer Real.pi.

Beweiskette:

1. Geometrische Reihenidentitaet.
2. Exakte Integral-Restgliedformel.
3. Positivitaet des Restintegrals.
4. Umwandlung rationaler Partialsummen.
5. Untere und obere Arkustangens-Schranken.
6. Machin-Identitaet.
7. Exakte Pi-Darstellung.
8. Rationale Pi-Intervallschranken.

Keine eigenen Axiome.
Keine sorry-Platzhalter.

Autor: Arton Duraku
ORCID: 0009-0005-8245-2848
Lizenz: CC BY-NC 4.0
Copyright (c) 2026 Arton Duraku
-/

set_option exponentiation.threshold 20000
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace MachinExakt

open Real
open Finset
open MeasureTheory
open intervalIntegral

/-!
============================================================
1. RATIONALE MACHIN-PARTIALSUMMEN
============================================================
-/

def arctanInvPartialSum (m K : ℕ) : ℚ :=
  ∑ k ∈ range K,
    ((-1 : ℚ) ^ k) /
      (((2 * k + 1 : ℕ) : ℚ) *
        ((m : ℚ) ^ (2 * k + 1)))

def arctanInvLower (m N : ℕ) : ℚ :=
  arctanInvPartialSum m (2 * N)

def arctanInvUpper (m N : ℕ) : ℚ :=
  arctanInvPartialSum m (2 * N + 1)

def piLowerMachin (N1 N2 : ℕ) : ℚ :=
  16 * arctanInvLower 5 N1 -
    4 * arctanInvUpper 239 N2

def piUpperMachin (N1 N2 : ℕ) : ℚ :=
  16 * arctanInvUpper 5 N1 -
    4 * arctanInvLower 239 N2

/-!
============================================================
2. GEOMETRISCHE REIHENIDENTITAET
============================================================
-/

lemma geom_alt_identity (t : ℝ) (K : ℕ) :
    (∑ k ∈ range K, (-t ^ 2) ^ k) *
        (1 + t ^ 2)
      =
    1 - (-t ^ 2) ^ K := by

  induction K with
  | zero =>
      simp

  | succ K ih =>
      rw [sum_range_succ, add_mul, ih, pow_succ]
      ring

/-!
============================================================
3. EXAKTE INTEGRAL-RESTGLIEDFORMEL
============================================================

    have h_pow_rel :
        (-t ^ 2) ^ K =
          (-1 : ℝ) ^ K * t ^ (2 * K) := by
      rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]

    field_simp [h_pos_denom]

    rw [← h_pow_rel]

    nlinarith [h_alg]

  have h_cont :
      Continuous
        (fun t : ℝ =>
          (-1 : ℝ) ^ K *
            (t ^ (2 * K) / (1 + t ^ 2))) := by

    apply Continuous.mul continuous_const

    apply Continuous.div
      (continuous_pow (2 * K))
      (continuous_const.add (continuous_pow 2))

    intro t

    exact ne_of_gt
      (add_pos_of_pos_of_nonneg
        zero_lt_one
        (sq_nonneg t))

  have h_ftc :=
    integral_eq_sub_of_hasDerivAt
      h_deriv
      (h_cont.intervalIntegrable 0 x)

  rw [intervalIntegral.integral_const_mul] at h_ftc

  have h_zero :
      Real.arctan 0 -
        ∑ k ∈ range K,
          ((-1 : ℝ) ^ k *
            (0 : ℝ) ^ (2 * k + 1)) /
            (2 * k + 1 : ℝ)
        = 0 := by
    simp

  linarith

/-!
============================================================
4. POSITIVITAET DES RESTINTEGRALS
============================================================
-/

lemma integral_remainder_pos
    (x : ℝ)
    (hx : x > 0)
    (K : ℕ) :

    ∫ t in (0 : ℝ)..x,
      t ^ (2 * K) / (1 + t ^ 2)
      > 0 := by

  apply integral_pos hx

  · apply Continuous.continuousOn

    apply Continuous.div
      (continuous_pow (2 * K))
      (continuous_const.add (continuous_pow 2))

    intro t

    exact ne_of_gt
      (add_pos_of_pos_of_nonneg
        zero_lt_one
        (sq_nonneg t))

  · intro t ht

    have h_den :
        0 ≤ 1 + t ^ 2 :=
      le_of_lt
        (add_pos_of_pos_of_nonneg
          zero_lt_one
          (sq_nonneg t))

    exact div_nonneg
      (pow_nonneg (le_of_lt ht.1) (2 * K))
      h_den

  · have hx2 :
        x / 2 > 0 := by
      linarith

    have h_den2 :
        1 + (x / 2) ^ 2 > 0 :=
      add_pos_of_pos_of_nonneg
        zero_lt_one
        (sq_nonneg (x / 2))

    refine
      ⟨x / 2,
        ⟨by linarith, by linarith⟩,
        ?_⟩

    exact div_pos
      (pow_pos hx2 (2 * K))
      h_den2

/-!
============================================================
5. RATIONALE UND REELLE PARTIALSUMMEN
============================================================
-/

lemma partialSum_cast_eq
    (m K : ℕ) :

    (arctanInvPartialSum m K : ℝ)
      =
    ∑ k ∈ range K,
      ((-1 : ℝ) ^ k *
        ((1 / (m : ℝ)) ^ (2 * k + 1))) /
        (2 * k + 1 : ℝ) := by

  dsimp [arctanInvPartialSum]

  push_cast

  refine sum_congr rfl fun k _ => ?_

  rw [one_div, inv_pow, div_eq_mul_inv, mul_inv]

  ring

/-!
============================================================
6. ARKUSTANGENS-INTERVALLSCHRANKEN
============================================================
      arctan_sub_partial_sum_integral
        (1 / (m : ℝ))
        (2 * N)

    have h_int :=
      integral_remainder_pos
        (1 / (m : ℝ))
        hx
        (2 * N)

    have h_sign :
        (-1 : ℝ) ^ (2 * N) = 1 :=
      Even.neg_one_pow (even_two_mul N)

    rw [
      h_sign,
      one_mul,
      ← partialSum_cast_eq
    ] at h_rem

    dsimp [arctanInvLower]

    linarith

  · have h_rem :=
      arctan_sub_partial_sum_integral
        (1 / (m : ℝ))
        (2 * N + 1)

    have h_int :=
      integral_remainder_pos
        (1 / (m : ℝ))
        hx
        (2 * N + 1)

    have h_sign :
        (-1 : ℝ) ^ (2 * N + 1) = -1 :=
      Odd.neg_one_pow ⟨N, rfl⟩

    rw [
      h_sign,
      neg_one_mul,
      ← partialSum_cast_eq
    ] at h_rem

    dsimp [arctanInvUpper]

    linarith

/-!
============================================================
7. MACHIN-IDENTITAET
============================================================

    calc
      4 * Real.arctan (1 / 5)
          =
        2 * (2 * Real.arctan (1 / 5)) := by
          ring

      _ =
        2 * Real.arctan (5 / 12) := by
          rw [h1]

      _ =
        Real.arctan (5 / 12) +
          Real.arctan (5 / 12) := by
            ring

      _ =
        Real.arctan (120 / 119) := by

          rw [Real.arctan_add]

          · congr 1
            norm_num

          · norm_num

  have h3 :
      Real.arctan (120 / 119) =
        Real.pi / 4 +
          Real.arctan (1 / 239) := by

    rw [← Real.arctan_one, Real.arctan_add]

    · congr 1
      norm_num

    · norm_num

  linarith

/-!
============================================================
8. EXAKTE PI-DARSTELLUNG
============================================================
-/

theorem machin_pi_exact :
    Real.pi =
      16 * Real.arctan (1 / 5) -
        4 * Real.arctan (1 / 239) := by

  have h := machin_pi_four

  linarith

/-!
============================================================
9. EXAKTE RATIONALE PI-INTERVALLSCHRANKEN
============================================================
-/

theorem pi_exact_interval_soundness
    (N1 N2 : ℕ) :

    Real.pi >
      (piLowerMachin N1 N2 : ℝ)
    ∧
    (piUpperMachin N1 N2 : ℝ) >
      Real.pi := by

  have h5 :=
    arctanInv_bounds 5 (by decide) N1

  have h239 :=
    arctanInv_bounds 239 (by decide) N2

  rw [machin_pi_exact]

  dsimp [
    piLowerMachin,
    piUpperMachin,
    arctanInvLower,
    arctanInvUpper
  ]

  push_cast

  constructor <;> linarith

/-!
============================================================
10. AXIOM-AUDIT
============================================================
-/

#print axioms geom_alt_identity

#print axioms arctan_sub_partial_sum_integral

#print axioms integral_remainder_pos

#print axioms partialSum_cast_eq

#print axioms arctanInv_bounds

#print axioms machin_pi_four

#print axioms machin_pi_exact

#print axioms pi_exact_interval_soundness

end MachinExakt
