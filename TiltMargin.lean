import ShortPower

/-! A polynomial in the three unnormalised moments, with no divisions.
Only strict positivity on the open interval is needed. -/
noncomputable section
open Real Set
namespace Selection

def tiltMargin (J : ℝ → ℝ) (β κ t : ℝ) : ℝ :=
  (J t * deriv (deriv J) t - (1-β)*(deriv J t)^2) * (1-κ*t^2/2) +
    κ*t*(J t * deriv J t)

theorem tilt_margin_ratio {J : ℝ → ℝ} (hp : ∀ t, 0 < J t)
    (hd : Differentiable ℝ J) (hd2 : Differentiable ℝ (deriv J))
    {β κ : ℝ} (hb : 0 < β)
    (hw : ∀ t ∈ Icc (-3:ℝ) 3, 0 < 1-κ*t^2/2)
    (hm : ∀ t ∈ Ioo (-3:ℝ) 3, 0 < tiltMargin J β κ t) :
    StrictMonoOn (fun t => deriv (fun y => J y ^ β) t / (1-κ*t^2/2))
      (Icc (-3:ℝ) 3) := by
  have hD (t : ℝ) : HasDerivAt (fun y => 1-κ*y^2/2) (-(κ*t)) t := by
    convert ((((hasDerivAt_id' t).pow 2).const_mul κ).div_const 2).const_sub (1:ℝ) using 1
    norm_num
    ring
  have hF (t : ℝ) (ht : t ∈ Icc (-3:ℝ) 3) :
      HasDerivAt (fun y => deriv (fun u => J u ^ β) y / (1-κ*y^2/2))
        (β * J t ^ (β-1-1) * tiltMargin J β κ t / (1-κ*t^2/2)^2) t := by
    convert (short_power_second hp hd (hd2 t).hasDerivAt β).div (hD t) (hw t ht).ne' using 1
    rw [((hd t).hasDerivAt.rpow_const (p := β) (Or.inl (hp t).ne')).deriv,
      show J t ^ (β-1) = J t ^ (β-1-1) * J t by
        rw [← Real.rpow_add_one (hp t).ne', sub_add_cancel]]
    unfold tiltMargin
    ring
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun t ht => (hF t ht).continuousAt.continuousWithinAt) ?_
  intro t ht
  rw [interior_Icc] at ht
  have he := Ioo_subset_Icc_self ht
  rw [(hF t he).deriv]
  exact div_pos (mul_pos (mul_pos hb (rpow_pos_of_pos (hp _) _)) (hm t ht))
    (sq_pos_of_pos (hw t he))

end Selection
