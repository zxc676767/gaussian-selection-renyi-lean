import ChordRatio
import NonregularGeometry
import GaussianCurvature

/-! Direct endpoint ratios for a short second log-gap. None of these
estimates use the shape or derivatives of the inverse profile. -/
noncomputable section
open Real Set
namespace Selection

theorem profile_tiny_exp {z : ℝ} (hz : 0 < z) :
    z + z^2/2 ≤ exp z - 1 ∧ z-z^2/2 ≤ 1-exp (-z) := by
  constructor
  · apply sub_nonneg.mp
    refine Profiles.chordNonneg (f := fun t => exp t - 1 - (t + t^2/2))
      (by norm_num) ?_ hz.le
    intro t _
    have ht := hasDerivAt_id' t
    refine ⟨_, ((hasDerivAt_exp t).sub_const 1).sub (ht.add ((ht.pow 2).div_const 2)),?_⟩
    norm_num
    linarith [add_one_le_exp t]
  apply sub_nonneg.mp
  refine Profiles.chordNonneg (f := fun t => 1 - exp (-t) - (t - t^2/2))
    (by norm_num) ?_ hz.le
  intro t _
  have ht := hasDerivAt_id' t
  refine ⟨_, (ht.neg.exp.const_sub 1).sub (ht.sub ((ht.pow 2).div_const 2)),?_⟩
  norm_num
  linarith [add_one_le_exp (-t)]

theorem profile_tiny_geometry {n : ℕ} {u c : Fin n → ℝ} (hu : Law u)
    {x y q : ℝ} (hx : 0 < x) (hy : 0 < y) (huq : q ≤ 1)
    (hM : 5 ≤ gaussianM u c (x+y))
    (hr : logGap (gaussianJ u c) (x+y) - logGap (gaussianJ u c) x = q) :
    y ≤ 0.21*q ∧ y*gaussianM u c x ≤ q ∧
      y*gaussianM u c (x+y) ≤ q+y^2/2 := by
  let K := logGap (gaussianJ u c)
  let M := gaussianM u c
  have hd : ∀ s, HasDerivAt K (M s) s := gaussianLogGap_deriv hu c
  have hm : StrictAnti (fun t => M t - t) := gaussianM_difference hu c
  have hh := Profiles.scoreGapSmall hx hy hd (gaussianM_pos hu c) hm hM hr (by linarith)
  have h1 : 3.5*y ≤ q := by
    linarith only [hh.2,mul_le_mul_of_nonneg_right hh.1 hy.le]
  have h2 : y ≤ 0.21*q := by
    linarith only [hh.2,mul_le_mul_of_nonneg_right
      (show y ≤ 0.3 by linarith only [h1,huq]) hy.le,hy]
  have hxy := lt_add_of_pos_right x hy
  have hcv : ConvexOn ℝ univ K :=
    MonotoneOn.convexOn_of_deriv
      (convex_univ) (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
      (by intro t ht s hs h; rw [(hd t).deriv,(hd s).deriv]; exact (gaussianM_increasing hu c).monotone h)
  have hS := hcv.le_slope_of_hasDerivAt (mem_univ _) (mem_univ _) hxy (hd x)
  rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxy)] at hS
  have hF (s : ℝ) : HasDerivAt (fun t => K t - t^2/2) (M s-s) s := by
    convert (hd s).sub (((hasDerivAt_id' s).pow 2).div_const 2) using 1
    norm_num
  have hcc : ConcaveOn ℝ univ (fun t => K t - t^2/2) := by
    apply AntitoneOn.concaveOn_of_deriv (convex_univ)
      (fun t _ => (hF t).continuousAt.continuousWithinAt)
      (fun t _ => (hF t).differentiableAt.differentiableWithinAt)
    intro t _ s _ h
    rw [(hF t).deriv,(hF s).deriv]
    exact hm.antitone h
  have hV := hcc.le_slope_of_hasDerivAt (mem_univ _) (mem_univ _) hxy (hF _)
  rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxy)] at hV
  change K (x+y) - K x = q at hr
  change _ ∧ y*M x ≤ q ∧ y*M (x+y) ≤ q+y^2/2
  exact ⟨h2,by linarith only [hr,hS],by linarith only [hr,hV]⟩

end Selection
