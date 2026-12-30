import NearDense

/-! An explicit, nonempty interval at each dimension. -/
noncomputable section
open Real Set
namespace Selection

theorem dense_log_estimate {b : ℝ} (hb : 0 < b) (hu : b ≤ 1/2000) :
    -(1+b)/b*log (1-exp (-(1/(25*b)))) ≤ 1687500*b^2 := by
  let E := exp (-(1/(25*b)))
  have he : E ≤ (75*b)^3 := by
    have h : exp (1/(25*b)) = exp (1/(75*b))^3 := by
      rw [← exp_nat_mul]
      congr 1
      push_cast
      ring
    unfold E
    rw [exp_neg,h,← inv_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [inv_le_comm₀ (exp_pos _) (by positivity),← one_div]
    linarith only [add_one_le_exp (1/(75*b))]
  have he' : E ≤ 1/2 := he.trans ((pow_le_pow_left₀ (show 0 ≤ 75*b by positivity)
    (show 75*b ≤ 75/2000 by linarith) 3).trans (by norm_num))
  have hpos : 0 < 1-E := by linarith
  have hlog : -log (1-E) ≤ 2*E := by
    rw [← log_inv]
    refine (log_le_sub_one_of_pos (inv_pos.mpr hpos)).trans ?_
    rw [sub_le_iff_le_add, inv_eq_one_div,div_le_iff₀ hpos]
    linarith only [mul_le_mul_of_nonneg_left he' (show 0 ≤ E from (exp_pos _).le)]
  have hbound : (1+b)/b ≤ 2/b :=
    div_le_div_of_nonneg_right (by linarith) hb.le
  rw [neg_div,neg_mul,← mul_neg]
  apply le_trans (mul_le_mul_of_nonneg_left hlog (show 0 ≤ (1+b)/b by positivity))
  apply le_trans (mul_le_mul hbound (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
    (mul_nonneg (by norm_num) (exp_pos _).le) (by positivity))
  rw [div_mul_eq_mul_div,div_le_iff₀ hb]
  linarith

theorem dense_effective {n : ℕ} {α h : ℝ} (hn : 1 < n) (ha : 1 < α)
    (hs : (α-1)*n ≤ 1/2000) (hh : log ((n:ℝ)-1) + 1687500*(α-1)^2 ≤ h) :
    DenseWindow n α h (1/(25*(α-1))) := by
  have hb := sub_pos.mpr ha
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hu : α-1 ≤ 1/2000 := by linarith only [hs,mul_lt_mul_of_pos_left hn' hb]
  refine ⟨ha,hn,by positivity,?_,?_⟩
  · have hlog := log_le_sub_one_of_pos (show 0 < 2*(n:ℝ) by positivity)
    have hr : (α-1)*(2*(1/(25*(α-1)))) = 2/25 := by field_simp; ring
    linarith only [hr,hs,hb,mul_le_mul_of_nonneg_left hlog hb.le]
  have hlog := dense_log_estimate hb hu
  rw [show 1+(α-1) = α by ring] at hlog
  unfold nearThreshold
  rw [neg_div,neg_mul] at hlog
  linarith only [hh,hlog]

theorem dense_nonempty {n : ℕ} {α : ℝ} (hn : 1 < n) (ha : 1 < α)
    (hs : (α-1)*n ≤ 1/2000) :
    log ((n:ℝ)-1) + 1687500*(α-1)^2 < log n := by
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hpos := sub_pos.mpr hn'
  have hl := log_le_sub_one_of_pos (div_pos hpos hn0)
  rw [log_div hpos.ne' hn0.ne',sub_div,div_self hn0.ne'] at hl
  have hb : 1687500*(α-1)^2 < 1/(n:ℝ) := by
    rw [lt_div_iff₀ hn0]
    have hp := sub_pos.mpr ha
    have hu : α-1 ≤ 1/2000 := by linarith only [hs,mul_lt_mul_of_pos_left hn' hp]
    linarith only [hu,mul_le_mul_of_nonneg_left hs hp.le]
  linarith only [hl,hb]

end Selection
