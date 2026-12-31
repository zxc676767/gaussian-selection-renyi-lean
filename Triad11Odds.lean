import RegScalar

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open Profiles
variable {β p q r z : ℝ}

theorem triad11_decay_cap (hz : 0 < z) : (1-exp (-z))*(1+z/2) ≤ z := by
  have h : 1 ≤ chordR z := by linarith only [hz,chordR_lower hz]
  rw [chordR,le_div_iff₀ (chordR_den_pos hz)] at h
  linarith only [h]

theorem triad11_exp2 : exp 2 < 7.4 := by
  rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
  linarith only [mul_le_mul exp_one_lt_d9.le exp_one_lt_d9.le (exp_pos 1).le (by norm_num)]

set_option maxHeartbeats 850000 in
theorem triad11_odds (hq : 0 < q)
    (hpp : p < 2) (h : 1.35 ≤ p → p*(4+q) ≤ 8.3) :
    exp p < 4*(1+exp (-q)) := by
  have he : 1+(2-p)+(2-p)^2/2 ≤ exp (2-p) := by
    linarith only [(profile_tiny_exp (sub_pos.mpr hpp)).1]
  have hi : exp (2-p)*exp p < 7.4 := by
    rw [← exp_add,sub_add_cancel]
    exact triad11_exp2
  rcases le_or_gt p 1.35 with hsmall|hlarge
  · have hm : 1.85 ≤ exp (2-p) := by
      linarith only [he,hsmall,pow_le_pow_left₀ (by norm_num)
        (show 0.65 ≤ 2-p by linarith only [hsmall]) 2]
    linarith only [hi,mul_le_mul_of_nonneg_right hm (exp_pos p).le,exp_pos (-q)]
  have h0 := h hlarge.le
  have hu : q ≤ 4 := by
    linarith only [h0,mul_le_mul_of_nonneg_right hlarge.le (show 0 ≤ 4+q by positivity)]
  have h1 : (4-q)^2 ≤ exp (-q)*(4+q)^2 := by
    have hh := triad11_decay_cap (half_pos hq)
    have h2 : 4-q ≤ exp (-(q/2))*(4+q) := by linarith only [hh]
    have h3 := pow_le_pow_left₀ (sub_nonneg.mpr hu) h2 2
    rw [mul_pow,← exp_nat_mul,show ((↑(2:ℕ)):ℝ)*(-(q/2)) = -q by push_cast;ring] at h3
    exact h3
  have h2 : 2*q-0.3 ≤ (2-p)*(4+q) := by linarith only [h0]
  have h3 : (4+q)*(2*q-0.3)+(2*q-0.3)^2/2 ≤
      (4+q)*((2-p)*(4+q))+((2-p)*(4+q))^2/2 := by
    have hh : 0 ≤ (4+q) + ((2-p)*(4+q)+(2*q-0.3))/2 := by
      linarith only [hq,mul_pos (sub_pos.mpr hpp) (show 0 < 4+q by positivity)]
    linarith only [mul_nonneg (sub_nonneg.mpr h2) hh]
  let A := (4+q)^2+(4+q)*(2*q-0.3)+(2*q-0.3)^2/2
  have hA : A ≤ exp (2-p)*(4+q)^2 := by
    unfold A
    linarith only [h3,mul_le_mul_of_nonneg_right he (sq_nonneg (4+q))]
  have h4 : 7.4*(4+q)^4 < 4*A*((4+q)^2+(4-q)^2) := by
    unfold A
    linarith only [hq,pow_pos hq 2,pow_pos hq 3,pow_pos hq 4]
  have h5 := mul_le_mul_of_nonneg_right hA
    (add_nonneg (sq_nonneg (4+q)) (sq_nonneg (4-q)))
  have h6 := mul_le_mul_of_nonneg_left h1
    (show 0 ≤ exp (2-p)*(4+q)^2 by positivity)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ exp (2-p)*(4+q)^4 by positivity)
  calc
    _ = exp (2-p)*exp p*(4+q)^4 := by ring
    _ < 7.4*(4+q)^4 := mul_lt_mul_of_pos_right hi (by positivity)
    _ < _ := h4
    _ = 4*(A*((4+q)^2+(4-q)^2)) := mul_assoc _ _ _
    _ ≤ 4*(exp (2-p)*(4+q)^2*((4+q)^2+(4-q)^2)) :=
      mul_le_mul_of_nonneg_left h5 (by norm_num)
    _ = 4*(exp (2-p)*(4+q)^2*(4+q)^2 + exp (2-p)*(4+q)^2*(4-q)^2) := by ring
    _ ≤ 4*(exp (2-p)*(4+q)^2*(4+q)^2 + exp (2-p)*(4+q)^2*(exp (-q)*(4+q)^2)) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl h6) (by norm_num)
    _ = _ := by ring

end Selection
