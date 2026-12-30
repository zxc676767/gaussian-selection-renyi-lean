import Slide10Form

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem slide10_move {x k d : ℝ} {p : ℝ → ℝ}
    (hp : ∀ t, cap10Free p t → log (p t) = k*osc9Z x t+d)
    (hm : Monotone p) (hn : ∀ t, 0 ≤ p t) (hk : 0 ≤ k)
    {s A : ℝ} (hs : 0 ≤ s) (ha : 0 < A) (K : ℝ) :
    ∀ᵐ t : ℝ, osc9Density (x+s) (slide10P p (x+s) k (d-log A) (s*K)) t =
      osc9Density x p t * slide10Weight x (k+1) K s t / A := by
  filter_upwards [mix9_interior hn] with t ht
  by_cases he : cap10Free p t
  · have hu : 0 ≤ slide10U x (k+1) s t :=
      mul_nonneg (by linarith only [hk]) (sub_nonneg.mpr
        (slide10_mono t (le_add_of_nonneg_right hs)))
    have ht' : 0 < p t := by
      obtain ⟨u,hv,hw⟩ := he
      exact hw.trans_le (hm hv.le)
    have hpt : p t = exp (k*osc9Z x t+d) := by rw [← hp t he,exp_log ht']
    have hz (u : ℝ) : gaussianPhi (t-u) = exp (osc9Z u t) :=
      (exp_log (gaussianPhi_pos _)).symm
    have heq : exp (osc9Z (x+s) t) * exp (k*osc9Z (x+s) t + (d-log A)) =
        exp (osc9Z x t) * exp (k*osc9Z x t+d) *
          exp (slide10U x (k+1) s t * (-1)) / A := by
      rw [← exp_add,← exp_add,← exp_add,div_eq_mul_inv,show A⁻¹ = exp (-log A) by rw [exp_neg,exp_log ha],← exp_add]
      congr 1
      unfold slide10U slide10H
      ring
    rw [osc9Density,slide10P,indicator_of_mem (show t ∈ {u | cap10Free p u} from he),
      osc9Density,hpt,hz (x+s),hz x,slide10Weight,slide10G,var9Weight,if_neg (not_lt_of_ge hu)]
    linear_combination gaussianOmega t * (1+s*K*slide10H (x+s) t) * heq
  rw [osc9Density,slide10P,indicator_of_not_mem (show t ∉ {u | cap10Free p u} from he),
    osc9Density,ht.resolve_left he]
  ring

end Selection
