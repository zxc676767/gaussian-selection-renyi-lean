import MillsConvex
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Integral.Bochner

/-! The centred secant determinant changes sign at the lower cutoff.
Taking its two-variable symmetrisation transfers the reference supporting
line, including the limiting line through the origin. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Selection

def momentZoneQ (u : ℝ) := if u = 0 then 0 else millsCoordinateQ u

theorem momentZoneQ_mills (x : ℝ) : momentZoneQ (millsL x) = millsQ x := by
  rw [momentZoneQ,if_neg (millsL_pos x).ne',millsCoordinateQ,millsX_l]

theorem momentZone_secant_pos {u x y : ℝ} (hu : 0 < u)
    (hx : u < millsL x) (hxy : x < y) :
    (millsQ x - momentZoneQ u) * (millsL y-u) ≤
      (millsQ y - momentZoneQ u) * (millsL x-u) := by
  have h := millsCoordinateQ_convex.convexOn.slope_mono_adjacent
    (mem_Ioi.mpr hu) (mem_Ioi.mpr (millsL_pos y)) hx (millsL_strict hxy)
  rw [div_le_div_iff₀ (sub_pos.mpr hx) (sub_pos.mpr (millsL_strict hxy))] at h
  simp only [millsCoordinateQ,millsX_l] at h
  rw [momentZoneQ,if_neg hu.ne',millsCoordinateQ]
  linarith only [h]

theorem momentZone_secant {u x y : ℝ} (hu : 0 ≤ u)
    (hx : u < millsL x) (hxy : x < y) :
    (millsQ x - momentZoneQ u) * (millsL y-u) ≤
      (millsQ y - momentZoneQ u) * (millsL x-u) := by
  rcases hu.eq_or_lt with h|h
  · subst u
    have hq : Tendsto millsQ atBot (𝓝 0) := by
      simpa only [zero_pow (by decide : 2 ≠ (0:ℕ)), sub_zero] using
        (millsL_left_limit.pow 2).sub millsV_left_limit
    have hl := (hq.const_sub (millsQ x)).mul (millsL_left_limit.const_sub (millsL y))
    have hr := (hq.const_sub (millsQ y)).mul (millsL_left_limit.const_sub (millsL x))
    rw [momentZoneQ,if_pos rfl]
    apply le_of_tendsto_of_tendsto hl hr
    filter_upwards [eventually_lt_atBot x] with t ht
    have hh := momentZone_secant_pos (millsL_pos t) (millsL_strict ht) hxy
    rwa [momentZoneQ_mills] at hh
  exact momentZone_secant_pos h hx hxy

theorem momentZone_secant_cross {u x y : ℝ} (hx : millsL x ≤ u) (hy : u < millsL y) :
    (millsQ y - momentZoneQ u) * (millsL x-u) ≤
      (millsQ x - momentZoneQ u) * (millsL y-u) := by
  rcases hx.eq_or_lt with h|h
  · subst u
    simp only [momentZoneQ_mills,sub_self,zero_mul,mul_zero,le_refl]
  have hh := millsCoordinateQ_convex.convexOn.slope_mono_adjacent
    (mem_Ioi.mpr (millsL_pos x)) (mem_Ioi.mpr (millsL_pos y)) h hy
  rw [div_le_div_iff₀ (sub_pos.mpr h) (sub_pos.mpr hy)] at hh
  simp only [millsCoordinateQ,millsX_l] at hh
  rw [momentZoneQ,if_neg ((millsL_pos x).trans h).ne',millsCoordinateQ]
  linarith only [hh]

theorem momentZone_symm {a b c d : ℝ → ℝ}
    (ha : Integrable a) (hb : Integrable b) (hc : Integrable c) (hd : Integrable d)
    (hp : ∀ x y : ℝ, x ≤ y → a x*d y + d x*a y ≤ b x*c y + c x*b y) :
    (∫ x, a x)*(∫ y, d y) ≤ (∫ x, b x)*(∫ y, c y) := by
  have h (x y : ℝ) : a x*d y + d x*a y ≤ b x*c y + c x*b y := by
    rcases le_total x y with h|h
    · exact hp x y h
    linarith only [hp y x h]
  have hint (x : ℝ) : a x*(∫ y, d y) + d x*(∫ y, a y) ≤
      b x*(∫ y, c y) + c x*(∫ y, b y) := by
    have ht := integral_mono ((hd.const_mul (a x)).add (ha.const_mul (d x)))
      ((hc.const_mul (b x)).add (hb.const_mul (c x))) (h x)
    simp only [Pi.add_apply] at ht
    rw [integral_add (hd.const_mul _) (ha.const_mul _),
      integral_add (hc.const_mul _) (hb.const_mul _)] at ht
    simp only [integral_mul_left] at ht
    exact ht
  have he := integral_mono ((ha.mul_const (∫ y, d y)).add (hd.mul_const (∫ y, a y)))
    ((hb.mul_const (∫ y, c y)).add (hc.mul_const (∫ y, b y))) hint
  simp only [Pi.add_apply] at he
  rw [integral_add (ha.mul_const _) (hd.mul_const _),
    integral_add (hb.mul_const _) (hc.mul_const _)] at he
  simp only [integral_mul_right] at he
  linarith only [he]

end Selection
