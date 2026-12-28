import ZertifikatBasis

namespace ZertifikatHierarchieTest

open FestkommaRundung ZertifikatBasis

def b0 : ℤ := blockLoZ S_val 5 0 10 0
def b1 : ℤ := blockLoZ S_val 5 10 10 0
def b2 : ℤ := blockLoZ S_val 5 20 10 0
def b3 : ℤ := blockLoZ S_val 5 30 10 0

lemma h_b0 : blockLoZ S_val 5 0 10 0 = b0 := rfl
lemma h_b1 : blockLoZ S_val 5 10 10 0 = b1 := rfl
lemma h_b2 : blockLoZ S_val 5 20 10 0 = b2 := rfl
lemma h_b3 : blockLoZ S_val 5 30 10 0 = b3 := rfl

def grp0 : ℤ := b0 + b1
def grp1 : ℤ := b2 + b3

lemma h_grp0 : b0 + b1 = grp0 := rfl
lemma h_grp1 : b2 + b3 = grp1 := rfl

theorem step_grp0 : sumLoZ S_val 5 20 0 = sumLoZ S_val 5 0 0 + grp0 := by
  rw [show 20 = 10 + 10 from rfl, sumLoZ_step_add, h_b1]
  rw [show 10 = 0 + 10 from rfl, sumLoZ_step_add, h_b0]
  rw [← h_grp0]
  ring

theorem step_grp1 : sumLoZ S_val 5 40 0 = sumLoZ S_val 5 20 0 + grp1 := by
  rw [show 40 = 30 + 10 from rfl, sumLoZ_step_add, h_b3]
  rw [show 30 = 20 + 10 from rfl, sumLoZ_step_add, h_b2]
  rw [← h_grp1]
  ring

def total_40 : ℤ := grp0 + grp1

lemma h_total_40 : grp0 + grp1 = total_40 := rfl

theorem agg_40 : sumLoZ S_val 5 40 0 = total_40 := by
  rw [step_grp1]
  rw [step_grp0]
  simp only [sumLoZ, zero_add]
  exact h_total_40

#print axioms step_grp0
#print axioms step_grp1
#print axioms agg_40

end ZertifikatHierarchieTest
