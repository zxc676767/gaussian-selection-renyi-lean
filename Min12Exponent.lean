import Inter11Ratio

noncomputable section
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace Selection

variable {p q β x y d C D : ℝ}

/-- Sign of the determinant for the affine pricing equations. -/
def min12Signal (x y p q d : ℝ) := y*(exp (d*p)-1) + x*(exp (d*(-q))-1)

theorem min12_secant (hp : 0 < p) (hb : 0 < β) (hd : β < d) :
    exp (β*p)-1 < β/d*(exp (d*p)-1) := by
  have hd' := hb.trans hd
  have ht : 0 < β/d := div_pos hb hd'
  have ht' : 0 < 1-β/d := sub_pos.mpr ((div_lt_one hd').mpr hd)
  have hh := strictConvexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ (d*p)) (mul_pos hd' hp).ne
    ht' ht (sub_add_cancel _ _)
  simp only [smul_eq_mul,mul_zero,zero_add,←mul_assoc,div_mul_cancel₀ β hd'.ne',exp_zero] at hh
  linarith only [hh]

theorem min12_signal_order (hp : 0 < p) (hx : 0 < x) (hy : 0 < y)
    (hb : 0 < β) (hz : min12Signal x y p q β = 0)
    (hs : min12Signal x y p q d ≤ 0) : d ≤ β := by
  by_contra! hd
  have hd' := hb.trans hd
  have ht : 0 < β/d := div_pos hb hd'
  have ht' : 0 < 1-β/d := sub_pos.mpr ((div_lt_one hd').mpr hd)
  have hh := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ (d*(-q)))
    ht'.le ht.le (sub_add_cancel _ _)
  simp only [smul_eq_mul,mul_zero,zero_add,←mul_assoc,div_mul_cancel₀ β hd'.ne',exp_zero] at hh
  unfold min12Signal at hz hs
  linarith only [hz,mul_le_mul_of_nonneg_left hh hx.le,
    mul_lt_mul_of_pos_left (min12_secant hp hb hd) hy, mul_nonpos_of_nonneg_of_nonpos ht.le hs]

def min12Lambda (x p t : ℝ) := t*x/(exp (t*p)-1)

theorem min12_lambda_slope {s : ℝ} (hx : 0 < x) (hp : 0 < p) (hs : 0 < s) (hs' : s ≤ 1) :
    ∃ w, HasDerivAt (min12Lambda x p) w s ∧ w*(1+exp p) < -x := by
  let E := exp (s*p)
  have hE : 0 < E := exp_pos _
  have hz : 0 < E-1 := sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos hs hp))
  have hc := localCut_log hz
  rw [show 1+(E-1)=E by ring,show 2+(E-1)=1+E by ring,
    div_lt_iff₀ (by positivity)] at hc
  have hlog : log E = s*p := log_exp _
  rw [hlog] at hc
  let w := (x*(E-1)-s*x*(E*p))/(E-1)^2
  refine ⟨w,?_,?_⟩
  · simpa only [min12Lambda,w,E,mul_one,one_mul] using
      ((hasDerivAt_id' s).mul_const x).div
        ((((hasDerivAt_id' s).mul_const p).exp).sub_const 1) hz.ne'
  have hw : w*(1+E) < -x := by
    unfold w
    rw [div_mul_eq_mul_div,div_lt_iff₀ (sq_pos_of_pos hz)]
    linarith only [mul_lt_mul_of_pos_left hc (mul_pos hx hE)]
  have hw' : w < 0 := neg_of_mul_neg_left (hw.trans (neg_neg_of_pos hx)) (by positivity)
  have hE' : E ≤ exp p := exp_le_exp.mpr (mul_le_of_le_one_left hp.le hs')
  linarith only [hw,mul_le_mul_of_nonpos_left hE' hw'.le]

theorem min12_lambda_cost (hx : 0 < x) (hp : 0 < p) (hC : 0 < C)
    (hD : D*(1+exp p) ≤ C*x) (hd : 0 < d) (h : d ≤ β) (hb : β ≤ 1) :
    min12Lambda x p β*C+β*D ≤ min12Lambda x p d*C+d*D := by
  rcases h.eq_or_lt with he|he
  · rw [he]
  let F := fun s => min12Lambda x p s*C+s*D
  have hh (s : ℝ) (hs : s ∈ Icc d β) : HasDerivAt F (deriv F s) s ∧ deriv F s < 0 := by
    obtain ⟨w,hw,h1⟩ := min12_lambda_slope hx hp (hd.trans_le hs.1) (hs.2.trans hb)
    have h2 : HasDerivAt F (w*C+D) s := by
      simpa only [F,one_mul] using (hw.mul_const C).add ((hasDerivAt_id' s).mul_const D)
    rw [h2.deriv]
    refine ⟨h2,?_⟩
    apply neg_of_mul_neg_left _ (show 0 ≤ 1+exp p by positivity)
    linarith only [hD,mul_lt_mul_of_pos_right h1 hC]
  obtain ⟨s,hs,hs'⟩ := exists_hasDerivAt_eq_slope F (deriv F) he
    (fun s hs => (hh s hs).1.continuousAt.continuousWithinAt)
    (fun s hs => (hh s (Ioo_subset_Icc_self hs)).1)
  have hm := (hh s (Ioo_subset_Icc_self hs)).2
  rw [hs',div_lt_iff₀ (sub_pos.mpr he)] at hm
  unfold F at hm
  linarith only [hm]

end Selection
