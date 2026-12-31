import Triad11Start

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {x y L R : ℝ} {f d e g : ℝ → ℝ}

theorem triad11_diag {A B D : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : R*A + (y/x)^2*L*B ≤ (1+y/x)^2*(-D)) :
    x*R*((A/(y- -x))/y) + y*L*((B/(-x-y))/(-x)) ≤ (x+y)*((D/(0- -x))/(0-y)) := by
  have hxy := add_pos hx hy
  apply le_of_mul_le_mul_left _ (mul_pos (mul_pos hx hy) hxy)
  convert mul_le_mul_of_nonneg_left h (sq_nonneg x) using 1
  · have e : y- -x = x+y := by ring
    have e' : -x-y = -(x+y) := by ring
    rw [e,e']
    simp only [div_neg,neg_div,neg_neg]
    field_simp [hxy.ne',hx.ne',hy.ne']
    ring
  simp only [zero_sub,neg_neg]
  field_simp
  ring

theorem triad11_ds_root {z a : ℝ} (h : z ≠ a) (ha : f a = 0) (hz : f z = 0)
    (hd : HasDerivAt f (d z) z) :
    HasDerivAt (dslope f a) (d z/(z-a)) z := by
  convert triad11_ds_deriv h ha hd using 1
  rw [triad11D,hz]
  have hn := sub_ne_zero.mpr h
  field_simp
  ring

theorem triad11_defect (hx : 0 < x) (hy : 0 < y)
    (hd : ∀ z ∈ Icc (-x) y, HasDerivAt f (d z) z)
    (hl : f (-x) = 0) (h0 : f 0 = 0) (hr : f y = 0)
    (h : R*d y + (y/x)^2*L*d (-x) ≤ (1+y/x)^2*(-d 0)) :
    triad11Bent x y L R (dslope (dslope (dslope f (-x)) y) 0) 0 1 := by
  have hx' := neg_neg_of_pos hx
  have hxy := hx'.trans hy
  have hl' := hd _ (left_mem_Icc.mpr hxy.le)
  have h0' := hd _ (show (0:ℝ) ∈ Icc (-x) y from ⟨hx'.le,hy.le⟩)
  have hr' := hd _ (right_mem_Icc.mpr hxy.le)
  have hz0 : dslope f (-x) 0 = 0 := by
    rw [triad11_ds_of_ne f hx'.ne' hl,h0,zero_div]
  have hzy : dslope f (-x) y = 0 := by
    rw [triad11_ds_of_ne f hxy.ne' hl,hr,zero_div]
  have hz0' : dslope (dslope f (-x)) y 0 = 0 := by
    rw [triad11_ds_of_ne _ hy.ne hzy,hz0,zero_div]
  have h0d := triad11_ds_root hx'.ne' hl h0 h0'
  have hyd := triad11_ds_root hxy.ne' hl hr hr'
  have h0d' := triad11_ds_deriv (d := fun z => d z/(z- -x)) hy.ne hzy h0d
  have hc := h0d'.deriv
  rw [triad11D,hz0,sub_zero] at hc
  unfold triad11Bent
  rw [one_mul,zero_add,one_mul,zero_sub,triad11_ds_of_ne _ hy.ne' hz0',
    triad11_ds_of_ne _ hx'.ne hz0',dslope_same,hyd.deriv,
    triad11_ds_of_ne _ hxy.ne hzy,dslope_same,hl'.deriv,dslope_same,hc]
  have hi : (0-y)*(d 0/(0- -x))/(0-y)^2 = d 0/(0- -x)/(0-y) := by
    have hy' := sub_ne_zero.mpr hy.ne
    rw [pow_two,mul_div_mul_left _ _ hy']
  rw [hi]
  simpa only [sub_zero] using triad11_diag hx hy h

/-- A failed positive diagonal test forces a reversed weighted chord of the third
derivative on a strictly interior contraction of the original triple. -/
theorem triad11_contraction (hx : 0 < x) (hy : 0 < y)
    (hd : ∀ z ∈ Icc (-x) y, HasDerivAt f (d z) z)
    (he : ∀ z ∈ Icc (-x) y, HasDerivAt d (e z) z)
    (hg : ∀ z ∈ Icc (-x) y, HasDerivAt e (g z) z)
    (hl : f (-x) = 0) (h0 : f 0 = 0) (hr : f y = 0)
    (h : R*d y + (y/x)^2*L*d (-x) ≤ (1+y/x)^2*(-d 0)) :
    Triad11Tilt x y L R g := by
  have hx' := neg_neg_of_pos hx
  have hxy := hx'.trans hy
  have hz0 : dslope f (-x) 0 = 0 := by
    rw [triad11_ds_of_ne f hx'.ne' hl,h0,zero_div]
  have hzy : dslope f (-x) y = 0 := by
    rw [triad11_ds_of_ne f hxy.ne' hl,hr,zero_div]
  have hz0' : dslope (dslope f (-x)) y 0 = 0 := by
    rw [triad11_ds_of_ne _ hy.ne hzy,hz0,zero_div]
  have hv (z) (hz : z ∈ Ioc (-x) y) := triad11_ds_deriv hz.1.ne' hl
    (hd z (Ioc_subset_Icc_self hz))
  have hc (z) (hz : z ∈ Icc (-x) y) : ContinuousAt (dslope (dslope f (-x)) y) z := by
    rcases eq_or_ne z y with rfl|hy'
    · exact continuousAt_dslope_same.mpr (hv _ ⟨hxy,le_rfl⟩).differentiableAt
    exact (continuousAt_dslope_of_ne hy').mpr (triad11_ds_cont (hd _ hz).differentiableAt _)
  apply triad11_moveA hx hy hl hd he hg
  apply triad11_moveB hx hy hzy hv
    (fun z hz => triad11_ds_second hz.1.ne' (hd z (Ioc_subset_Icc_self hz))
      (he z (Ioc_subset_Icc_self hz)))
  exact triad11_moveC hx hy hz0' hc
    (fun z hz => triad11_ds_deriv hz.2.ne hzy (hv _ ⟨hz.1,hz.2.le⟩))
    (triad11_defect hx hy hd hl h0 hr h)

end Selection
