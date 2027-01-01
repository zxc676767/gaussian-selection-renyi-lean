import Diagonal17Quantitative

/-! A two-power function that vanishes at two positive points has
strictly negative values on the two exterior intervals when the coefficient
of the lower power is positive. No upper cutoff on the powers is needed. -/
noncomputable section
open Real Set
namespace Selection

def arc18Bend (p q a b c z : ℝ) := a*z^p - b*z^q - c
def arc18Slope (p q a b z : ℝ) := z^(p-1) * (a*p - b*q*z^(q-p))

variable {p q a b c u v z : ℝ}

theorem arc18_slope (hz : 0 < z) :
    HasDerivAt (arc18Bend p q a b c) (arc18Slope p q a b z) z := by
  have hp := (Real.hasDerivAt_rpow_const (x := z) (p := p) (Or.inl hz.ne')).const_mul a
  have hq := (Real.hasDerivAt_rpow_const (x := z) (p := q) (Or.inl hz.ne')).const_mul b
  unfold arc18Bend arc18Slope
  have he : z^(q-1) = z^(p-1)*z^(q-p) := by rw [←Real.rpow_add hz];congr 1;ring
  convert (hp.sub hq).sub_const c using 1
  rw [he]
  ring

theorem arc18_mvt (hu : 0 < u) (hv : u < v) (p q a b c : ℝ) :
    ∃ w ∈ Ioo u v, arc18Slope p q a b w =
      (arc18Bend p q a b c v - arc18Bend p q a b c u)/(v-u) := by
  apply exists_hasDerivAt_eq_slope _ _ hv
  · exact fun z hz => (arc18_slope (p := p) (q := q) (a := a) (b := b) (c := c)
      (hu.trans_le hz.1)).continuousAt.continuousWithinAt
  exact fun z hz => arc18_slope (hu.trans hz.1)

theorem arc18_outside (hp : 0 < p) (hq : p < q) (ha : 0 < a)
    (hu : 0 < u) (hv : u < v)
    (h1 : arc18Bend p q a b c u = 0) (h2 : arc18Bend p q a b c v = 0)
    (hz : 0 < z) (ho : z < u ∨ v < z) :
    arc18Bend p q a b c z < 0 := by
  obtain ⟨w,hw,he⟩ := arc18_mvt hu hv p q a b c
  have hw' := hu.trans hw.1
  rw [h1,h2,sub_self,zero_div,arc18Slope] at he
  have h : a*p = b*q*w^(q-p) := sub_eq_zero.mp
    ((mul_eq_zero.mp he).resolve_left (Real.rpow_pos_of_pos hw' _).ne')
  have hb : 0 < b*q := pos_of_mul_pos_left ((mul_pos ha hp).trans_eq h) (Real.rpow_pos_of_pos hw' _).le
  rcases ho with hl|hr
  · obtain ⟨t,ht,et⟩ := arc18_mvt hz hl p q a b c
    have ht' := hz.trans ht.1
    have hm := Real.rpow_lt_rpow ht'.le (ht.2.trans hw.1) (sub_pos.mpr hq)
    have hs : 0 < arc18Slope p q a b t := mul_pos (Real.rpow_pos_of_pos ht' _)
      (sub_pos.mpr ((mul_lt_mul_of_pos_left hm hb).trans_eq h.symm))
    rw [et,lt_div_iff₀ (sub_pos.mpr hl),h1] at hs
    linarith only [hs]
  obtain ⟨t,ht,et⟩ := arc18_mvt (hu.trans hv) hr p q a b c
  have hm := Real.rpow_lt_rpow hw'.le (hw.2.trans ht.1) (sub_pos.mpr hq)
  have hs : arc18Slope p q a b t < 0 := mul_neg_of_pos_of_neg
    (Real.rpow_pos_of_pos ((hu.trans hv).trans ht.1) _)
    (sub_neg.mpr (h.trans_lt (mul_lt_mul_of_pos_left hm hb)))
  rw [et,div_lt_iff₀ (sub_pos.mpr hr),h2] at hs
  linarith only [hs]

end Selection

