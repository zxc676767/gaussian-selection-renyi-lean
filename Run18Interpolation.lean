import Run18Bend

/-! Power interpolation through three ordered nodes. The derivative
after removal of a positive factor has two zeros between the nodes. -/
noncomputable section
open Real Set
namespace Selection

def arc18Error (r s t P Q z : ℝ) := z^t-P*z^r-Q*z^s
def arc18Der (r s t P Q z : ℝ) :=
  z^(r-1)*arc18Bend (t-r) (s-r) t (Q*s) (P*r) z

variable {r s t P Q a b c u v z : ℝ}

theorem arc18_diff (hz : 0 < z) :
    HasDerivAt (arc18Error r s t P Q) (arc18Der r s t P Q z) z := by
  have hr := (Real.hasDerivAt_rpow_const (x := z) (p := r) (Or.inl hz.ne')).const_mul P
  have hs := (Real.hasDerivAt_rpow_const (x := z) (p := s) (Or.inl hz.ne')).const_mul Q
  have ht := Real.hasDerivAt_rpow_const (x := z) (p := t) (Or.inl hz.ne')
  have he (w : ℝ) : z^(w-1) = z^(r-1)*z^(w-r) := by rw [←Real.rpow_add hz];congr 1;ring
  unfold arc18Error arc18Der arc18Bend
  convert (ht.sub hr).sub hs using 1
  rw [he t,he s]
  ring

theorem arc18_mean (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hu : 0 ≤ u) (hv : u < v) (P Q : ℝ) :
    ∃ w ∈ Ioo u v, arc18Der r s t P Q w =
      (arc18Error r s t P Q v - arc18Error r s t P Q u)/(v-u) := by
  apply exists_hasDerivAt_eq_slope _ _ hv
  · have h : Continuous (arc18Error r s t P Q) := by
      unfold arc18Error
      fun_prop (disch := positivity)
    exact h.continuousOn
  exact fun z hz => arc18_diff (hu.trans_lt hz.1)

theorem arc18_between (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hu : 0 < u) (hv : u < v)
    (he : arc18Error r s t P Q u = arc18Error r s t P Q v) :
    ∃ w ∈ Ioo u v, arc18Bend (t-r) (s-r) t (Q*s) (P*r) w = 0 := by
  obtain ⟨w,hw,h⟩ := arc18_mean hr hs ht hu.le hv P Q
  rw [he,sub_self,zero_div,arc18Der] at h
  exact ⟨w,hw,(mul_eq_zero.mp h).resolve_left
    (Real.rpow_pos_of_pos (hu.trans hw.1) _).ne'⟩

theorem arc18_total (hc : 0 < c) (hb : c < b) (ha : b < a) (ha' : a ≤ 1)
    (hr : 0 < r) (ht : r < t) (hs : t < s)
    (h1 : arc18Error r s t P Q c = arc18Error r s t P Q b)
    (h2 : arc18Error r s t P Q b = arc18Error r s t P Q a) :
    1 < P+Q := by
  have ht' := hr.trans ht
  have hs' := ht'.trans hs
  obtain ⟨u,hu,he⟩ := arc18_between hr hs' ht' hc hb h1
  obtain ⟨v,hv,hf⟩ := arc18_between hr hs' ht' (hc.trans hb) ha h2
  have hdec (z : ℝ) (hz : 0 < z) (ho : z < u ∨ v < z) :
      arc18Der r s t P Q z < 0 :=
    mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hz _)
      (arc18_outside (sub_pos.mpr ht) (sub_lt_sub_right hs r) ht'
        (hc.trans hu.1) (hu.2.trans hv.1) he hf hz ho)
  obtain ⟨w,hw,hw'⟩ := arc18_mean hr hs' ht' le_rfl hc P Q
  have hL := hdec w hw.1 (Or.inl (hw.2.trans hu.1))
  rw [hw',div_lt_iff₀ (sub_pos.mpr hc),zero_mul,sub_neg] at hL
  have hR : arc18Error r s t P Q 1 ≤ arc18Error r s t P Q a := by
    rcases ha'.eq_or_lt with h|h
    · rw [h]
    obtain ⟨w,hw,hw'⟩ := arc18_mean hr hs' ht' ((hc.trans hb).trans ha).le h P Q
    have hh := hdec w (((hc.trans hb).trans ha).trans hw.1) (Or.inr (hv.2.trans hw.1))
    rw [hw',div_lt_iff₀ (sub_pos.mpr h),zero_mul,sub_neg] at hh
    exact hh.le
  have h := hR.trans_lt ((h1.trans h2).symm.trans_lt hL)
  simp only [arc18Error,Real.zero_rpow hr.ne',Real.zero_rpow hs'.ne',
    Real.zero_rpow ht'.ne',Real.one_rpow] at h
  linarith only [h]

end Selection

