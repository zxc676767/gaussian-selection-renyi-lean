import Clip10Shape

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

def clip10Poly (b u : ℝ) := 2*u^3 - 3*b*u^2

theorem clip10_right {b u v : ℝ} (hb : b ≤ u) (h : u ≤ v) (hu : 0 ≤ u) :
    clip10Poly b u ≤ clip10Poly b v := by
  have hv : 0 ≤ v := hu.trans h
  have ht : 0 ≤ 2*u^2+2*u*v+2*v^2-3*b*(u+v) := by
    linarith only [mul_le_mul_of_nonneg_right hb (add_nonneg hu hv),sq_nonneg (v-u),
      mul_nonneg (sub_nonneg.mpr h) (add_nonneg hu hv)]
  unfold clip10Poly
  linarith only [mul_nonneg (sub_nonneg.mpr h) ht]

theorem clip10_middle {b u v : ℝ} (hu : 0 ≤ u) (h : u ≤ v) (hb : v ≤ b) :
    clip10Poly b v ≤ clip10Poly b u := by
  have hv := hu.trans h
  have ht : 2*u^2+2*u*v+2*v^2-3*b*(u+v) ≤ 0 := by
    linarith only [mul_le_mul_of_nonneg_right hb (add_nonneg hu hv),
      mul_nonneg (sub_nonneg.mpr h) (add_nonneg hu hv),mul_nonneg (sub_nonneg.mpr h) hu]
  unfold clip10Poly
  linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) ht]

theorem clip10_increment {f : ℝ → ℝ} (hf : LipschitzWith 1 f) {x y : ℝ} (h : x ≤ y) :
    f y-f x ≤ y-x := by
  have hd := hf.dist_le_mul y x
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h),NNReal.coe_one,one_mul] at hd
  exact (le_abs_self _).trans hd

theorem clip10_touch {f : ℝ → ℝ} (hm : Monotone f) (hf : LipschitzWith 1 f)
    {a c : ℝ} (hc : a ≤ c) (he : f c = c-a) (t : ℝ) :
    clip10Poly (c-a) (f t) ≤ clip10Poly (c-a) (clip10H a t) := by
  rcases le_total t a with h|h
  · have hv := (hm (h.trans hc)).trans_eq he
    rw [clip10H,max_eq_right (sub_nonpos.mpr h)]
    have hi : 0 ≤ 3*(c-a)-2*f t := by linarith only [hc,hv]
    unfold clip10Poly
    linarith only [mul_nonneg (sq_nonneg (f t)) hi]
  rw [clip10H,max_eq_left (sub_nonneg.mpr h)]
  rcases le_total t c with hh|hh
  · exact clip10_middle (sub_nonneg.mpr h) (by linarith only [clip10_increment hf hh,he])
      ((hm hh).trans_eq he)
  exact clip10_right (he.symm.trans_le (hm hh)) (by linarith only [clip10_increment hf hh,he])
    ((sub_nonneg.mpr hc).trans (he.symm.trans_le (hm hh)))

end Selection
