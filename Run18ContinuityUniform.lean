import Run18ContinuityTangent
import Run18ContinuityBound

/-! A finite-dimensional error bound uniform on the closed simplex. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p : Fin n → ℝ} {a x : ℝ}

theorem continuity18_error (ha : 1 < a) (hx : x ∈ Icc (0:ℝ) 1) :
    x^a ≤ x + (a-1)*(x*log x) + (a-1)^2 := by
  have ht := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha.le)
    (Real.log_nonpos hx.1 hx.2)
  have h := mul_le_mul_of_nonneg_left (continuity18_excess (neg_nonneg.mpr ht)) hx.1
  rw [neg_neg,← continuity18_identity ha hx.1] at h
  have he := mul_le_mul_of_nonneg_left (continuity18_second hx) (sq_nonneg (a-1))
  linarith only [h,he]

theorem continuity18_upper (hp : Law p) (ha : 1 < a) :
    ∑ i, (p i)^a ≤ 1 - (a-1)*mix18H p + n*(a-1)^2 := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    continuity18_error ha (show p i ∈ Icc (0:ℝ) 1 from ⟨hp.1 i,law_le_one hp i⟩))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hp.2] at h
  simpa only [mix18H,mul_neg,sub_neg_eq_add] using h

theorem continuity18_uniform (hp : Law p) (ha : 1 < a) :
    entropy a p ≤ mix18H p ∧ mix18H p ≤ entropy a p + n*(a-1) := by
  have hb := sub_pos.mpr ha
  have hl := Real.log_le_log (exp_pos _) (continuity18_lower hp ha)
  rw [Real.log_exp] at hl
  have hu := (Real.log_le_sub_one_of_pos (power_sum_pos hp a)).trans
    (sub_le_sub_right (continuity18_upper hp ha) 1)
  have he : entropy a p * (1-a) = log (∑ i, p i ^ a) :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr ha.ne)
  constructor
  · apply le_of_mul_le_mul_left _ hb
    linarith only [he,hl]
  · apply le_of_mul_le_mul_left _ hb
    linarith only [he,hu]

end Selection
