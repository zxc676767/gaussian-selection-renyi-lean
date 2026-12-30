import DualPrimitive
import Mathlib.MeasureTheory.Integral.Bochner

/-! Differentiation of a one-sided exponential tilt. The linear extension
on negative parameters keeps the derivative dominated without any
two-sided exponential moment assumption. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Selection

def var9Weight (a s : ℝ) := if s < 0 then 1 + s*(-a) else exp (s*(-a))
def var9Speed (a s : ℝ) := if s < 0 then -a else exp (s*(-a)) * (-a)

theorem var9_derivative (a s : ℝ) :
    HasDerivAt (var9Weight a) (var9Speed a s) s := by
  have hd : HasDerivAt (fun u => 1+u*(-a)) (-a) s := by
    simpa using (((hasDerivAt_id' s).mul_const (-a)).const_add 1)
  have he : HasDerivAt (fun u => exp (u*(-a))) (exp (s*(-a)) * (-a)) s := by
    simpa using ((hasDerivAt_id' s).mul_const (-a)).exp
  rcases lt_trichotomy s 0 with h|h|h
  · rw [var9Speed,if_pos h]
    exact hd.congr_of_eventuallyEq (by
      filter_upwards [gt_mem_nhds h] with u hu
      simp only [var9Weight,if_pos hu])
  · subst s
    have hl : HasDerivWithinAt (var9Weight a) (-a) (Iic 0) 0 := by
      apply hd.hasDerivWithinAt.congr
      · intro u hu
        rcases (mem_Iic.mp hu).eq_or_lt with h|h
        · simp [h,var9Weight]
        simp [var9Weight,h]
      · simp [var9Weight]
    have hr : HasDerivWithinAt (var9Weight a) (-a) (Ici 0) 0 := by
      simp only [zero_mul,exp_zero,one_mul] at he
      apply he.hasDerivWithinAt.congr
      · intro u hu
        simp [var9Weight,not_lt_of_ge (mem_Ici.mp hu)]
      · simp [var9Weight]
    simpa [var9Speed,Iic_union_Ici] using hl.union hr
  rw [var9Speed,if_neg (not_lt_of_ge h.le)]
  exact he.congr_of_eventuallyEq (by
    filter_upwards [lt_mem_nhds h] with u hu
    simp only [var9Weight,if_neg (not_lt_of_ge hu.le)])

theorem var9_control {a : ℝ} (ha : 0 ≤ a) (s : ℝ) : |var9Speed a s| ≤ |a| := by
  unfold var9Speed
  split
  · simp
  next h =>
    rw [abs_mul,abs_neg,abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (le_of_not_gt h) (neg_nonpos.mpr ha)))

end Selection
