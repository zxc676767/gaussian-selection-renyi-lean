import Run18PolyTransit

/-! The scaled middle region has the same upper bound at both ends. -/
noncomputable section
open Real SharpGap
namespace Selection

variable {b w S U d e v : ℝ}

theorem poly18_scaled (hb : 0 < b) (hw : 0 < w) (hw' : 2*b*w^2 = 1)
    (h : w ≤ U) (h' : U ≤ 3*w) :
    U + 1/(b*U) + b*U*(3*w-U)^2/3 ≤ 11*w/3 := by
  have hp := hw.trans_le h
  have hi : 1/(b*U) = 2*w^2/U := (div_eq_div_iff (by positivity) hp.ne').mpr
    (by linarith only [congrArg (fun x : ℝ => x*U) hw'])
  rw [hi]
  apply le_of_mul_le_mul_right _ (show 0 < 6*w^2*U by positivity)
  have he : 2*w^2/U * (6*w^2*U) = 12*w^4 := by field_simp;ring
  rw [add_mul,add_mul,he]
  have hg : 0 ≤ (U-w)*(3*w-U)*((U-w)^2+3*w^2) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')) (by positivity)
  have hx : 2*b*w^2*(U^2*(3*w-U)^2) = 1*(U^2*(3*w-U)^2) := by rw [hw']
  linarith only [hg,hx]

theorem poly18_high (hb : 0 < b) (hw : 0 < w) (hw' : 2*b*w^2 = 1)
    (h : w ≤ U) (hd : 0 ≤ d) (he : 0 ≤ e) (hu : S ≤ U+d/2) (hs : S ≤ 3*w)
    (hl : rise d (b*U) ≤ fall e v) : S+e < 11*w/3 := by
  have hz := mul_pos hb (hw.trans_le h)
  rcases le_total U (3*w) with hU|hU
  · exact (poly18_displacement hd he hz hl hu hs hU).trans_le (poly18_scaled hb hw hw' h hU)
  have hl' : b*U ≤ fall e v := (rank_rise_basic hd _).trans hl
  have hh : e*(b*U) < 1 :=
    (mul_le_mul_of_nonneg_left hl' he).trans_lt (poly18_fall he)
  have hh' : 1 ≤ 2*w/3*(b*U) := by
    linarith only [hw',mul_le_mul_of_nonneg_left hU (show 0 ≤ b*w by positivity)]
  linarith only [hs,lt_of_mul_lt_mul_right (hh.trans_le hh') hz.le]

end Selection
