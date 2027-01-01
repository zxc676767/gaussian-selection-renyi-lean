import NormalLogTail

/-! A common supporting line for logarithms of shifted Gaussian cdfs. -/
noncomputable section
open Real Set
namespace Selection

theorem value18_tangent (v x : ℝ) :
    log (gaussianPhi x) ≤ gaussianOmega v * (x-v) := by
  have hd (t : ℝ) : HasDerivAt (fun y => log (gaussianPhi y)) (gaussianOmega t) t :=
    (gaussianPhi_deriv t).log (gaussianPhi_pos t).ne'
  have hc : Continuous (fun y => log (gaussianPhi y)) :=
    continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hh {a b : ℝ} (h : a < b) : ∃ c ∈ Ioo a b,
      gaussianOmega c * (b-a) = log (gaussianPhi b) - log (gaussianPhi a) := by
    obtain ⟨c,hh,hy⟩ := exists_hasDerivAt_eq_slope _ _ h hc.continuousOn (fun t _ => hd t)
    exact ⟨c,hh,(eq_div_iff (sub_pos.mpr h).ne').mp hy⟩
  have hl := log_neg (gaussianPhi_pos v) (gaussianPhi_lt_one v)
  rcases lt_trichotomy v x with h|h|h
  · obtain ⟨c,hh',hy⟩ := hh h
    linarith only [hl,hy,mul_lt_mul_of_pos_right (gaussianOmega_strictAnti hh'.1) (sub_pos.mpr h)]
  · rw [h] at hl
    rw [h,sub_self,mul_zero]
    exact hl.le
  obtain ⟨c,hh',hy⟩ := hh h
  linarith only [hl,hy,mul_lt_mul_of_pos_right (gaussianOmega_strictAnti hh'.2) (sub_pos.mpr h)]

theorem value18_product {ι : Type*} (s : Finset ι) (a : ι → ℝ) (v t : ℝ) :
    (∏ j ∈ s, gaussianPhi (t + -a j)) ≤
      exp (gaussianOmega v * ((s.card:ℝ)*(t-v) - ∑ j ∈ s, a j)) := by
  have h : 0 < ∏ j ∈ s, gaussianPhi (t + -a j) :=
    Finset.prod_pos fun j _ => gaussianPhi_pos _
  rw [← log_le_iff_le_exp h,log_prod s (fun j => gaussianPhi (t + -a j)) (fun j _ => (gaussianPhi_pos _).ne')]
  refine (Finset.sum_le_sum (fun j (_ : j ∈ s) => value18_tangent v (t + -a j))).trans_eq ?_
  rw [←Finset.mul_sum]
  simp_rw [show ∀ j, t + -a j - v = (t-v)-a j by intro j; ring]
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]

end Selection
