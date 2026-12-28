import FestkommaRundung

namespace ZertifikatBasis

open FestkommaRundung

def S_val : ℤ := (10 : ℤ) ^ 10030

def blockLoZ (S : ℤ) (m offset : ℕ) : ℕ → ℤ → ℤ
  | 0, acc => acc
  | k + 1, acc =>
      blockLoZ S m offset k
        (acc + termLoZ S m (offset + k))

def blockHiZ (S : ℤ) (m offset : ℕ) : ℕ → ℤ → ℤ
  | 0, acc => acc
  | k + 1, acc =>
      blockHiZ S m offset k
        (acc + termHiZ S m (offset + k))

lemma sumLoZ_split
    (S : ℤ) (m a b : ℕ) (acc : ℤ) :
    sumLoZ S m (a + b) acc =
      sumLoZ S m a (blockLoZ S m a b acc) := by
  induction b generalizing acc with
  | zero =>
      simp [blockLoZ]
  | succ b ih =>
      rw [Nat.add_succ]
      simp only [sumLoZ, blockLoZ]
      exact ih (acc + termLoZ S m (a + b))

lemma sumHiZ_split
    (S : ℤ) (m a b : ℕ) (acc : ℤ) :
    sumHiZ S m (a + b) acc =
      sumHiZ S m a (blockHiZ S m a b acc) := by
  induction b generalizing acc with
  | zero =>
      simp [blockHiZ]
  | succ b ih =>
      rw [Nat.add_succ]
      simp only [sumHiZ, blockHiZ]
      exact ih (acc + termHiZ S m (a + b))

lemma sumLoZ_acc
    (S : ℤ) (m a : ℕ) (z : ℤ) :
    sumLoZ S m a z =
      z + sumLoZ S m a 0 := by
  induction a generalizing z with
  | zero =>
      simp [sumLoZ]
  | succ a ih =>
      simp only [sumLoZ, zero_add]
      rw [
        ih (z + termLoZ S m a),
        ih (termLoZ S m a)
      ]
      ring

lemma sumHiZ_acc
    (S : ℤ) (m a : ℕ) (z : ℤ) :
    sumHiZ S m a z =
      z + sumHiZ S m a 0 := by
  induction a generalizing z with
  | zero =>
      simp [sumHiZ]
  | succ a ih =>
      simp only [sumHiZ, zero_add]
      rw [
        ih (z + termHiZ S m a),
        ih (termHiZ S m a)
      ]
      ring

lemma sumLoZ_step_add
    (S : ℤ) (m a b : ℕ) :
    sumLoZ S m (a + b) 0 =
      sumLoZ S m a 0 +
        blockLoZ S m a b 0 := by
  rw [sumLoZ_split]
  rw [sumLoZ_acc]
  ring

lemma sumHiZ_step_add
    (S : ℤ) (m a b : ℕ) :
    sumHiZ S m (a + b) 0 =
      sumHiZ S m a 0 +
        blockHiZ S m a b 0 := by
  rw [sumHiZ_split]
  rw [sumHiZ_acc]
  ring

#print axioms sumLoZ_split
#print axioms sumHiZ_split
#print axioms sumLoZ_acc
#print axioms sumHiZ_acc
#print axioms sumLoZ_step_add
#print axioms sumHiZ_step_add

end ZertifikatBasis
