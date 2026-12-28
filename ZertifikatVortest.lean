import ZertifikatBasis

namespace ZertifikatVortest

open FestkommaRundung
open ZertifikatBasis

set_option maxHeartbeats 0
set_option maxRecDepth 4096

-- ============================================================
-- 1. SKALIERUNG
-- ============================================================

def S_val : ℤ := (10 : ℤ) ^ 10030

lemma S_val_pos :
    0 < S_val := by
  unfold S_val
  positivity

-- ============================================================
-- 2. UNTERE BLOECKE
-- ============================================================

def v0 : ℤ :=
  blockLoZ S_val 5 0 10 0

def v1 : ℤ :=
  blockLoZ S_val 5 10 10 0

def v2 : ℤ :=
  blockLoZ S_val 5 20 10 0

-- ============================================================
-- 3. OBERE BLOECKE
-- ============================================================

def h0 : ℤ :=
  blockHiZ S_val 239 0 10 0

def h1 : ℤ :=
  blockHiZ S_val 239 10 10 0

-- ============================================================
-- 4. BLOCKIDENTITAETEN
-- ============================================================

lemma c_v0 :
    blockLoZ S_val 5 0 10 0 = v0 := by
  rfl

lemma c_v1 :
    blockLoZ S_val 5 10 10 0 = v1 := by
  rfl

lemma c_v2 :
    blockLoZ S_val 5 20 10 0 = v2 := by
  rfl

lemma c_h0 :
    blockHiZ S_val 239 0 10 0 = h0 := by
  rfl

lemma c_h1 :
    blockHiZ S_val 239 10 10 0 = h1 := by
  rfl

-- ============================================================
-- 5. UNTERE AGGREGATION
-- ============================================================

theorem test_agg_lo :
    sumLoZ S_val 5 30 0 =
      v0 + v1 + v2 := by

  rw [
    show 30 = 20 + 10 from rfl,
    sumLoZ_step_add
  ]

  rw [
    show 20 = 10 + 10 from rfl,
    sumLoZ_step_add
  ]

  rw [
    show 10 = 0 + 10 from rfl,
    sumLoZ_step_add
  ]

  simp only [sumLoZ, zero_add]

  rw [c_v0, c_v1, c_v2]

  ring

-- ============================================================
-- 6. OBERE AGGREGATION
-- ============================================================

theorem test_agg_hi :
    sumHiZ S_val 239 20 0 =
      h0 + h1 := by

  rw [
    show 20 = 10 + 10 from rfl,
    sumHiZ_step_add
  ]

  rw [
    show 10 = 0 + 10 from rfl,
    sumHiZ_step_add
  ]

  simp only [sumHiZ, zero_add]

  rw [c_h0, c_h1]

  ring

-- ============================================================
-- 7. KOMBINIERTE MACHIN-BLOCKSUMME
-- ============================================================

def machinBlockTest : ℤ :=
  16 * (v0 + v1 + v2) -
    4 * (h0 + h1)

theorem test_machin_aggregation :
    16 * sumLoZ S_val 5 30 0 -
      4 * sumHiZ S_val 239 20 0
      =
    machinBlockTest := by

  rw [test_agg_lo, test_agg_hi]

  rfl

-- ============================================================
-- 8. DEKLARATIONSPRUEFUNG
-- ============================================================

#check S_val_pos

#check c_v0
#check c_v1
#check c_v2

#check c_h0
#check c_h1

#check test_agg_lo
#check test_agg_hi

#check test_machin_aggregation

-- ============================================================
-- 9. AXIOM-AUDIT
-- ============================================================

#print axioms c_v0
#print axioms c_v1
#print axioms c_v2

#print axioms c_h0
#print axioms c_h1

#print axioms test_agg_lo
#print axioms test_agg_hi

#print axioms test_machin_aggregation

end ZertifikatVortest
