import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace QuadraturHierarchie

def machinTerm5 (k : ℕ) : ℚ :=
  ((-1 : ℚ) ^ k) * 16 / ((2 * k + 1 : ℚ) * (5 : ℚ) ^ (2 * k + 1))

def machinTerm239 (k : ℕ) : ℚ :=
  ((-1 : ℚ) ^ k) * 4 / ((2 * k + 1 : ℚ) * (239 : ℚ) ^ (2 * k + 1))

def machinTerm (k : ℕ) : ℚ :=
  machinTerm5 k - machinTerm239 k

def grp0 : ℚ :=
  machinTerm 0 + machinTerm 1 + machinTerm 2 + machinTerm 3 + machinTerm 4

def grp1 : ℚ :=
  machinTerm 5 + machinTerm 6 + machinTerm 7 + machinTerm 8 + machinTerm 9

def L0 : ℚ := 31415926535897 / 10000000000000
def U0 : ℚ := 31415926535898 / 10000000000000

def L1 : ℚ := -1 / 1000000000000000
def U1 : ℚ :=  1 / 1000000000000000

theorem step_grp0 : L0 ≤ grp0 ∧ grp0 ≤ U0 := by
  unfold L0 U0 grp0 machinTerm machinTerm5 machinTerm239
  norm_num

theorem step_grp1 : L1 ≤ grp1 ∧ grp1 ≤ U1 := by
  unfold L1 U1 grp1 machinTerm machinTerm5 machinTerm239
  norm_num

theorem agg_40 : L0 + L1 ≤ grp0 + grp1 ∧ grp0 + grp1 ≤ U0 + U1 := by
  have h0 := step_grp0
  have h1 := step_grp1
  constructor <;> linarith

#print axioms step_grp0
#print axioms step_grp1
#print axioms agg_40

end QuadraturHierarchie
