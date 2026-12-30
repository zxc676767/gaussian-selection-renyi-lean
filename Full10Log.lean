import Short9Amplify

/-! Two elementary logarithm bounds on the factors of 1+y give
a stronger estimate beyond the lower contact threshold. -/
noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {β x : ℝ}

theorem full10_log (hy : 0 < x) :
    2*x/(4+x) + 2*x/(4+3*x) < log (1+x) := by
  have he : (1+x/2)*(1+x/(2+x)) = 1+x := by
    field_simp
    ring
  have h1 := localCut_log (show 0 < x/2 by positivity)
  have h2 := localCut_log (show 0 < x/(2+x) by positivity)
  rw [← he,Real.log_mul (by positivity) (by positivity)]
  apply lt_of_eq_of_lt _ (add_lt_add h1 h2)
  congr 1 <;> field_simp <;> ring

theorem full10_compare (hx : 9 ≤ x) :
    short9AmpPade x ≤ 72*x/(144+x)+72*x/(144+3*x) := by
  have hp : 0 < x := by linarith only [hx]
  rw [short9AmpPade,div_add_div _ _ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg x),sq_nonneg x]

theorem full10_pade (hb : 0 < β) (hu : β ≤ 1/36) (hx : 9 ≤ x) :
    short9AmpPade x < log (1+β*x)/β := by
  have hp : 0 < x := by linarith only [hx]
  rw [lt_div_iff₀ hb]
  apply lt_of_le_of_lt _ (full10_log (mul_pos hb hp))
  apply le_trans (mul_le_mul_of_nonneg_right (full10_compare hx) hb.le)
  rw [add_mul,div_mul_eq_mul_div,div_mul_eq_mul_div]
  apply add_le_add
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ β*x^2 by positivity)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ β*x^2 by positivity)]

theorem full10_long (hp : Law p) (hv : ∀ i, 0 < p i → v i ≤ 0)
    (ht : ∃ i, 0 < p i ∧ v i = 0)
    (hb : 0 < β) (hb' : β ≤ 1/36)
    (hm : 3.75 ≤ gaussianM p v x) (hu : gaussianM p v x ≤ 5)
    (hy : gaussianM p v x - x ≤ 5/4) :
    logGap (gaussianJ p v) x < log (1+β*x*gaussianM p v x)/β := by
  let m := gaussianM p v x
  let r := m/gaussianOmega (m-x)
  have he : r * gaussianOmega (m-x) = m := div_mul_cancel₀ _ (gaussianOmega_pos _).ne'
  obtain ⟨hr,hk⟩ := tilt_power_bound hp hv ht (x := x) (by linarith only [hm,hy]) rfl he
  have hx' : 2.5 ≤ x := by linarith only [hm,hy]
  have he' : 9 ≤ gaussianM p v x*x := by
    linarith only [mul_le_mul hm hx' (by norm_num) (gaussianM_pos hp v x).le]
  have h := full10_pade hb hb' he'
  rw [show β*(gaussianM p v x*x) = β*x*gaussianM p v x by ring] at h
  refine lt_of_le_of_lt (hk.trans ?_) h
  rcases le_total m x with hmx|hmx
  · obtain ⟨i,hi,hv'⟩ := ht
    have hh : x/2 ≤ m := by simpa [m,gaussianM,hv'] using gaussianJ_slope hp hi v (-x)
    exact short9_amp_negative hm hu hmx hh hr
  exact short9_amp_positive hm hu (sub_nonneg.mpr hmx) hy hr he

end Selection
