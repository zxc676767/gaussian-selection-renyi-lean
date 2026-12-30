import Slide10Kernel

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

def slide10Bound (x k K t : ℝ) :=
  k*slide10W (x+1) t*(1+K*slide10H (x+1) t) +
    (1+k*slide10H (x+1) t)*(K*slide10H (x+1) t+K*slide10W (x+1) t)

theorem slide10_bound_pg (x k K : ℝ) : Pg9 (slide10Bound x k K) := by
  have hw : Pg9 (slide10W (x+1)) := pg9_shift _
  have hh := slide10_h (x+1)
  exact (((Pg9.cn k).mul hw).mul ((Pg9.cn 1).add ((Pg9.cn K).mul hh))).add
    (((Pg9.cn 1).add ((Pg9.cn k).mul hh)).mul
      (((Pg9.cn K).mul hh).add ((Pg9.cn K).mul hw)))

theorem slide10_control (x : ℝ) {k K s : ℝ} (hk : 0 ≤ k) (hK : 0 ≤ K)
    (hs : |s| ≤ 1) (t : ℝ) :
    |slide10Speed x k K s t| ≤ slide10Bound x k K t := by
  have h := (le_abs_self s).trans hs
  have hp := slide10_pos (x+s) t
  have hj : slide10H (x+s) t ≤ slide10H (x+1) t := slide10_mono t (by linarith only [h] : x+s ≤ x+1)
  have hw : slide10W (x+s) t ≤ slide10W (x+1) t :=
    gaussianOmega_strictAnti.antitone (sub_le_sub_left (by linarith only [h]) _)
  have h0 : 0 < slide10W (x+s) t := gaussianOmega_pos _
  have ha : |slide10G x k s t| ≤ 1+k*slide10H (x+1) t := by
    unfold slide10G var9Weight
    split
    next hd =>
      rw [abs_of_nonneg (by linarith only [hd] : 0 ≤ 1+slide10U x k s t*(-1))]
      unfold slide10U
      nlinarith only [mul_le_mul_of_nonneg_left
        (slide10_mono t (by linarith : x ≤ x+1)) hk, mul_nonneg hk hp]
    next hd =>
      rw [abs_of_pos (exp_pos _)]
      exact (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (le_of_not_gt hd)
        (by norm_num))).trans (le_add_of_nonneg_right (mul_nonneg hk (slide10_pos _ _)))
  have hb : |s*K| ≤ K := by
    rw [abs_mul,abs_of_nonneg hK]
    exact mul_le_of_le_one_left hK hs
  have hc : |1+s*K*slide10H (x+s) t| ≤ 1+K*slide10H (x+1) t := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one,abs_mul,abs_of_nonneg hp]
    exact add_le_add le_rfl (mul_le_mul hb hj hp hK)
  have hd : |K*slide10H (x+s) t+s*K*slide10W (x+s) t| ≤
      K*slide10H (x+1) t+K*slide10W (x+1) t := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg hK hp),abs_mul,abs_of_pos h0]
    exact add_le_add (mul_le_mul_of_nonneg_left hj hK) (mul_le_mul hb hw h0.le hK)
  unfold slide10Speed slide10Bound
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_mul,abs_of_nonneg (mul_nonneg hk h0.le)]
    have hf : |var9Speed 1 (slide10U x k s t)| ≤ 1 := by
      simpa using var9_control (by norm_num : (0:ℝ) ≤ 1) (slide10U x k s t)
    exact mul_le_mul ((mul_le_of_le_one_left (mul_nonneg hk h0.le) hf).trans
      (mul_le_mul_of_nonneg_left hw hk)) hc (abs_nonneg _) (mul_nonneg hk (h0.le.trans hw))
  rw [abs_mul]
  exact mul_le_mul ha hd (abs_nonneg _) ((abs_nonneg _).trans ha)

end Selection
