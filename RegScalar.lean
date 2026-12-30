import ChordStationary
import ProfileTiny
import Mathlib.Data.Complex.ExponentialBounds

/-! The two endpoint coefficients suffice for one middle label if
the first log-ratio is at least two, or if the second interval
satisfies an exponential test. No terminal score cutoff is used. -/
noncomputable section
open Real Set Profiles
namespace Selection

theorem reg_first_chord {β p q r : ℝ} (hb : 0 < β) (hb' : β ≤ 1/4)
    (hp : 2 ≤ p) (hq : 0 < q) (hr : 0 < r)
    (hs : 1-exp (-(β*q)) = r*(exp (β*p)-1)) :
    (1+r)^2 < chordF β q + r^2/chordF β p := by
  have hp0 : 0 < p := by linarith only [hp]
  have hb1 : β ≤ 1 := by linarith only [hb']
  have hLam : 0 < chordSlope β := by unfold chordSlope; linarith only [hb']
  have hz : (2+2*β)*β ≤ exp (β*p)-1 := by
    have hh := mul_le_mul_of_nonneg_left hp hb.le
    linarith only [(profile_tiny_exp (mul_pos hb hp0)).1,hh,
      pow_le_pow_left₀ (by positivity) hh 2]
  have hq' : (2+2*β)*r ≤ chordS β q := by
    rw [chordS,hs,le_div_iff₀ hb]
    linarith only [mul_le_mul_of_nonneg_left hz hr.le]
  have hl : 2 ≤ chordSlope β*(2+2*β) := by
    unfold chordSlope
    linarith only [hb,mul_le_mul_of_nonneg_right hb' hb.le]
  have ht : 2*r ≤ chordSlope β*chordS β q := by
    linarith only [mul_le_mul_of_nonneg_right hl hr.le,mul_le_mul_of_nonneg_left hq' hLam.le]
  have hh := mul_lt_mul_of_pos_left (chordS_strict hb hp0 hr hs) hLam
  have hk : chordSlope β*r^2*p < (chordSlope β)^2*chordS β q^2/2 := by
    linarith only [mul_lt_mul_of_pos_left hh hr,
      mul_le_mul_of_nonneg_right ht (show 0 ≤ chordSlope β*chordS β q by linarith only [ht,hr])]
  rw [show r^2 / chordF β p = r^2 * (1 / chordF β p) from (mul_one_div _ _).symm]
  linarith only [ht,hk,chordF_quadratic hb hb1 hq,
    mul_le_mul_of_nonneg_left (chordF_inv_lower hb hb1 hp0) (sq_nonneg r)]

theorem reg_last_chord {β p q r : ℝ} (hb : 0 < β) (hb' : β ≤ 1/4)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hs : 1-exp (-(β*q)) = r*(exp (β*p)-1))
    (he : 1+r*(2+q) < exp (3*q/4)) :
    (1+r)^2 < chordF β q + r^2/chordF β p := by
  have hb1 : β ≤ 1 := by linarith only [hb']
  have hf : exp (3*q/4) ≤ chordF β q := by
    have hh := chordR_lower (mul_pos hb hq)
    exact le_trans (exp_le_exp.mpr (show 3*q/4 ≤ (1-β)*q by
      linarith only [mul_le_mul_of_nonneg_right hb' hq.le]))
      (le_mul_of_one_le_right (exp_pos _).le (by linarith only [hh,mul_pos hb hq]))
  have hl : chordSlope β * p ≤ p := by
    unfold chordSlope
    linarith only [mul_pos hb hp]
  have hpq : r*(chordSlope β*p) < q := by
    linarith only [mul_le_mul_of_nonneg_left hl hr.le,chordS_strict hb hp hr hs,
      chordS_bound hb hq,mul_nonneg hb.le (sq_nonneg (chordS β q))]
  rw [show r^2 / chordF β p = r^2 * (1 / chordF β p) from (mul_one_div _ _).symm]
  linarith only [hf,he,mul_lt_mul_of_pos_left hpq hr,
    mul_le_mul_of_nonneg_left (chordF_inv_lower hb hb1 hp) (sq_nonneg r)]

theorem reg_last_exp {q x y : ℝ} (hq : 9 ≤ q) (hx : 0.1 ≤ x)
    (hy : 0 < y) (hyq : y^2 ≤ 4*q) :
    1+y/x*(2+q) < exp (3*q/4) := by
  have h0 : 0 < q := by linarith only [hq]
  have hr : y/x ≤ 20*q/3 := by
    have h1 : y ≤ 2*q/3 := by
      by_contra! h
      linarith only [hyq,mul_le_mul_of_nonneg_right hq h0.le,
        mul_pos (sub_pos.mpr h) (show 0 < y+2*q/3 by positivity)]
    rw [div_le_iff₀ (by linarith only [hx] : 0 < x)]
    linarith only [h1,mul_le_mul_of_nonneg_left hx h0.le]
  have he : 9*(9:ℝ)^2 ≤ exp (27/4) := by
    have hl := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
      (show 2.7 ≤ exp 1 by linarith [exp_one_gt_d9]) 7
    rw [← exp_nat_mul] at hl
    norm_num at hl
    have hh := mul_le_mul hl (add_one_le_exp (-(1/4))) (by norm_num) (exp_pos _).le
    rw [← exp_add,show (7:ℝ)+ -(1/4)=27/4 by norm_num] at hh
    linarith only [hh]
  have ht : q/9 ≤ exp ((3*q/4-27/4)/2) :=
    by linarith only [hq,add_one_le_exp ((3*q/4-27/4)/2)]
  have hw := mul_le_mul he (pow_le_pow_left₀ (by positivity) ht 2) (by positivity) (exp_pos _).le
  rw [sq (exp _),← exp_add,← exp_add,show 27/4 + ((3*q/4-27/4)/2+(3*q/4-27/4)/2) =
      3*q/4 by ring] at hw
  linarith only [hw,mul_le_mul_of_nonneg_right hr (show 0 ≤ 2+q by positivity),
    hq,mul_le_mul_of_nonneg_right hq h0.le]

theorem reg_scalar {β p q r m : ℝ} (hb : 0 < β) (hb' : β ≤ 1/4)
    (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hm : 1 ≤ m)
    (hs : 1-exp (-(β*q)) = r*(exp (β*p)-1))
    (hw : 2 ≤ m ∨ 2 ≤ p ∨ 1+r*(2+q) < exp (3*q/4)) :
    (1+r)^2/m < chordF β q + r^2/chordF β p := by
  rcases hw with h|h
  · apply lt_of_le_of_lt (div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) h)
    exact lt_of_le_of_lt (le_add_of_nonneg_right (by positivity))
      (chord257 hb (by linarith) hp hq hr hs)
  apply lt_of_le_of_lt (div_le_self (sq_nonneg _) hm)
  rcases h with h|h
  · exact reg_first_chord hb hb' h hq hr hs
  exact reg_last_chord hb hb' hp hq hr hs h

end Selection
