import Inter11Nine

noncomputable section
open Real Set Profiles
namespace Selection
variable {n : ℕ} {u c : Fin n → ℝ} {x y q : ℝ} {i j : Fin n}

theorem tail11_first (hu : Law u) (hi : i ∈ positiveSupport u)
    (hj : j ∈ positiveSupport u) (hne : i ≠ j)
    (hx : 0 ≤ x) (hy : 0 < y) (hcj : c j = -(x+y))
    (hr : logGap (gaussianJ u c) (x+y) - logGap (gaussianJ u c) x = q) :
    y*gaussianM u c x ≤ q ∧ y*gaussianM u c (x+y) ≤ q +
      (1-1/((positiveSupport u).card : ℝ))*y^2/2 := by
  let K := logGap (gaussianJ u c)
  let M := gaussianM u c
  let C := 1-1/((positiveSupport u).card : ℝ)
  have hd : ∀ s, HasDerivAt K (M s) s := gaussianLogGap_deriv hu c
  have hxy := lt_add_of_pos_right x hy
  have hcv : ConvexOn ℝ univ K :=
    MonotoneOn.convexOn_of_deriv
      (convex_univ) (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
      (by intro t ht s hs h; rw [(hd t).deriv,(hd s).deriv]; exact (gaussianM_increasing hu c).monotone h)
  have hS := hcv.le_slope_of_hasDerivAt (mem_univ _) (mem_univ _) hxy (hd x)
  rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxy)] at hS
  have hF (s : ℝ) : HasDerivAt (fun t => K t - C*t^2/2) (M s-C*s) s := by
    convert (hd s).sub ((((hasDerivAt_id' s).pow 2).const_mul C).div_const 2) using 1
    ring
  have hD (s : ℝ) : HasDerivAt (fun t => M t-C*t) (deriv M s-C) s := by
    simpa only [mul_one] using
      (((gaussianM_smooth hu c).1 s).hasDerivAt.sub ((hasDerivAt_id' s).const_mul C))
  have hcc : ConcaveOn ℝ (Icc 0 (x+y)) (fun t => K t - C*t^2/2) := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
      (fun t _ => (hF t).continuousAt.continuousWithinAt)
      (fun t _ => (hF t).hasDerivWithinAt) (fun t _ => (hD t).hasDerivWithinAt)
    intro t ht
    exact sub_nonpos.mpr (profile_fisher_cap hu hi hj hne hcj t (interior_subset ht)).le
  have hV := hcc.le_slope_of_hasDerivAt ⟨hx,hxy.le⟩
    ⟨hx.trans hxy.le,le_rfl⟩ hxy (hF _)
  rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxy)] at hV
  change K (x+y) - K x = q at hr
  change y*M x ≤ q ∧ y*M (x+y) ≤ q+C*y^2/2
  exact ⟨by linarith only [hr,hS],by linarith only [hr,hV]⟩

end Selection
