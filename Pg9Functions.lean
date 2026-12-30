import Pg9Bound
import Osc9Low
import MaxIntegrable

noncomputable section
open Set Real
namespace Selection

theorem pg9_w : Pg9 gaussianOmega := by
  apply ((Pg9.cn (gaussianOmega 0)).add Pg9.arg.abs).mono
    (continuous_iff_continuousAt.mpr fun x => (gaussianOmega_deriv x).continuousAt)
  intro t
  rw [abs_of_pos (gaussianOmega_pos _)]
  exact gaussianOmega_affine_bound t

theorem pg9_shift (x : ℝ) : Pg9 (fun t => gaussianOmega (t-x)) := by
  apply ((Pg9.cn (gaussianOmega 0)).add (Pg9.arg.sub (Pg9.cn x)).abs).mono
    (pg9_w.1.comp (continuous_id.sub continuous_const))
  intro t
  change |gaussianOmega (t-x)| ≤ _
  rw [abs_of_pos (gaussianOmega_pos _)]
  exact gaussianOmega_affine_bound _

theorem pg9_L : Pg9 millsL := Pg9.arg.add pg9_w
theorem pg9_V : Pg9 millsV := (Pg9.cn 1).sub (pg9_L.mul pg9_w)
theorem pg9_Q : Pg9 millsQ := (pg9_L.pow 2).sub pg9_V
theorem pg9_R : Pg9 wr9R := by
  have he : wr9R = fun t => (millsL t)^3 - 3*millsL t*millsV t + gaussianOmega t*millsQ t := by
    ext t
    rw [wr9R,div_eq_iff (millsL_pos t).ne']
    unfold wr9_r millsQ millsV
    ring
  rw [he]
  exact ((pg9_L.pow 3).sub (((Pg9.cn 3).mul pg9_L).mul pg9_V)).add (pg9_w.mul pg9_Q)

theorem pg9_F (m q d l : ℝ) : Pg9 (osc9Variation m q d l) := by
  have he : osc9Variation m q d l = osc9F (-d-m*q+l*m) (q+2*q^2/m^2-l) (m-4*q/m) :=
    funext (osc9_coordinate m q d l)
  rw [he]
  unfold osc9F
  exact ((pg9_R.add (Pg9.cn _)).add ((Pg9.cn _).mul pg9_L)).add ((Pg9.cn _).mul pg9_Q)

theorem pg9_Z (x : ℝ) : Pg9 (osc9Z x) := by
  have hd : Differentiable ℝ (osc9Z x) := fun t => (osc9_zdiff x t).differentiableAt
  have hh : Pg9 (fun t => gaussianOmega (t-x) + gaussianOmega (-x)) :=
    (pg9_shift x).add (Pg9.cn _)
  have hm : Pg9 (fun t => osc9Z x t - osc9Z x 0) := by
    apply (hh.mul Pg9.arg.abs).mono (hd.continuous.sub continuous_const)
    intro t
    rcases lt_trichotomy t 0 with h|h|h
    · obtain ⟨u,hu,he⟩ := exists_deriv_eq_slope (osc9Z x) h hd.continuous.continuousOn hd.differentiableOn
      rw [(osc9_zdiff x u).deriv,eq_div_iff (sub_pos.mpr h).ne'] at he
      rw [abs_sub_comm,← he,abs_mul,abs_of_pos (gaussianOmega_pos _),zero_sub,abs_neg]
      exact mul_le_mul_of_nonneg_right
        ((gaussianOmega_strictAnti.antitone (sub_le_sub_right hu.1.le _)).trans
          (le_add_of_nonneg_right (gaussianOmega_pos _).le)) (abs_nonneg t)
    · simp [h]
    obtain ⟨u,hu,he⟩ := exists_deriv_eq_slope (osc9Z x) h hd.continuous.continuousOn hd.differentiableOn
    rw [(osc9_zdiff x u).deriv,eq_div_iff (sub_pos.mpr h).ne'] at he
    rw [← he,abs_mul,abs_of_pos (gaussianOmega_pos _),sub_zero]
    exact mul_le_mul_of_nonneg_right
      ((gaussianOmega_strictAnti.antitone (show -x ≤ u-x by linarith only [hu.1])).trans
        (le_add_of_nonneg_left (gaussianOmega_pos _).le)) (abs_nonneg t)
  simpa only [sub_add_cancel] using hm.add (Pg9.cn (osc9Z x 0))

end Selection
