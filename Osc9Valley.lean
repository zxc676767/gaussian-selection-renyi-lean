import Cross9Step
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
open Real Set
namespace Selection
variable {f g b k d : ℝ → ℝ} {x y z t : ℝ}

theorem osc9_slope (hf : ∀ u, HasDerivAt f (g u * b u) u)
    (hb : ∀ u, 0 < b u) (hxy : x < y) :
    ∃ s ∈ Ioo x y, (f x < f y → 0 < g s) ∧ (f y < f x → g s < 0) := by
  have hd : Differentiable ℝ f := fun u => (hf u).differentiableAt
  obtain ⟨s,hs,he⟩ := exists_deriv_eq_slope f hxy hd.continuous.continuousOn hd.differentiableOn
  rw [(hf s).deriv] at he
  refine ⟨s,hs,fun h => pos_of_mul_pos_left ?_ (hb s).le,fun h => neg_of_mul_neg_left ?_ (hb s).le⟩
  · rw [he]
    exact div_pos (sub_pos.mpr h) (sub_pos.mpr hxy)
  · rw [he]
    exact div_neg_of_neg_of_pos (sub_neg.mpr h) (sub_pos.mpr hxy)

theorem osc9_valley (hf : ∀ u, HasDerivAt f (g u * b u) u)
    (hb : ∀ u, 0 < b u) (hg : ∀ u, HasDerivAt g (k u * d u) u)
    (hd : ∀ u, 0 < d u) (hk : Cross9Up k)
    (htx : t < x) (hxy : x < y) (hyz : y < z)
    (hx : f x < f t) : f y < max (f x) (f z) := by
  by_contra! h
  have h1 := (le_max_left _ _).trans h
  have h2 := (le_max_right _ _).trans h
  obtain ⟨u,hu,_,hu'⟩ := osc9_slope hf hb htx
  obtain ⟨v,hv,hv'⟩ : ∃ s ∈ Ioo x y, 0 ≤ g s := by
    have hdf : Differentiable ℝ f := fun s => (hf s).differentiableAt
    obtain ⟨s,hs,he⟩ := exists_deriv_eq_slope f hxy hdf.continuous.continuousOn hdf.differentiableOn
    rw [(hf s).deriv] at he
    refine ⟨s,hs,nonneg_of_mul_nonneg_left ?_ (hb s)⟩
    rw [he]
    exact div_nonneg (sub_nonneg.mpr h1) (sub_pos.mpr hxy).le
  obtain ⟨w,hw,hw'⟩ : ∃ s ∈ Ioo y z, g s ≤ 0 := by
    have hdf : Differentiable ℝ f := fun s => (hf s).differentiableAt
    obtain ⟨s,hs,he⟩ := exists_deriv_eq_slope f hyz hdf.continuous.continuousOn hdf.differentiableOn
    rw [(hf s).deriv] at he
    refine ⟨s,hs,nonpos_of_mul_nonpos_left ?_ (hb s)⟩
    rw [he]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h2) (sub_pos.mpr hyz).le
  obtain ⟨a,ha,ha',_⟩ := osc9_slope hg hd (hu.2.trans hv.1)
  have hka := ha' ((hu' hx).trans_le hv')
  have hdg : Differentiable ℝ g := fun s => (hg s).differentiableAt
  have hvw := hv.2.trans hw.1
  obtain ⟨s,hs,he⟩ := exists_deriv_eq_slope g hvw hdg.continuous.continuousOn hdg.differentiableOn
  rw [(hg s).deriv] at he
  have hks := hk (ha.2.trans hs.1) hka.le
  have hns := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hw'.trans hv')) (sub_pos.mpr hvw).le
  rw [← he] at hns
  exact (not_lt_of_ge hns) (mul_pos hks (hd s))

end Selection
