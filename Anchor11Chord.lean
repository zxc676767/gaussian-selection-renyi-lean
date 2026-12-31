import Anchor11Cubic

/-! A polynomial upper bound for the weighted large-mass gap. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open Profiles
variable {β z p q r : ℝ}

theorem anchor11_increment (hz : 0 ≤ z) (hu : z ≤ 9/4) :
    exp z*(1-exp (-z)) ≤ z*(1+0.53*z)*(1+z/3) := by
  rw [mul_sub, mul_one,←exp_add, add_neg_cancel,exp_zero]
  linarith only [anchor11_exp_pos hz hu,sq_nonneg z,
    mul_le_mul_of_nonneg_left hu (sq_nonneg z)]

theorem anchor11_chord_raw (hb : 0 < β) (hu : β ≤ 1/4)
    (hp : 0 < p) (hr : 0 < r)
    (hs : 1-exp (-(β*q)) = r*(exp (β*p)-1))
    (hc : chordF β q + r^2 / chordF β p ≤ (1+r)^2) :
    p*(chordF β q-1) ≤ 2*chordS β q + chordSlope β*(chordS β q)^2 := by
  have h1 := chordS_strict hb hp hr hs
  have h2 := chordF_inv_lower hb (by linarith only [hu]) hp
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg r)
  rw [mul_one_div] at h3
  have h4 : chordF β q - 1 ≤ 2*r+chordSlope β*r^2*p := by linarith only [hc,h3]
  have h5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos hr hp).le h1.le 2)
    (show 0 ≤ chordSlope β by unfold chordSlope; linarith only [hu])
  linarith only [mul_le_mul_of_nonneg_left h4 hp.le,h5,h1]

theorem anchor11_chord_scale (hb : 0 < β) (hu : β ≤ 1/4)
    (hq : 0 < q) (h9 : q ≤ 9) :
    exp (β*q)*(2*chordS β q + chordSlope β*(chordS β q)^2) ≤
      (2*q+1.1*q^2)*(1+β*q/3) := by
  have hz := mul_pos hb hq
  have hU : β*q ≤ 9/4 := by linarith only [mul_le_mul hu h9 hq.le (by norm_num)]
  have h1 : exp (β*q)*chordS β q ≤ q*(1+0.53*(β*q))*(1+β*q/3) := by
    rw [chordS,← mul_div_assoc,div_le_iff₀ hb]
    linarith only [anchor11_increment hz.le hU]
  have h2 : exp (β*q)*(chordS β q)^2 ≤ q^2*(1+β*q/3) := by
    rw [chordS,div_pow,←mul_div_assoc,div_le_iff₀ (pow_pos hb 2)]
    linarith only [anchor11_cosh hz.le hU]
  have h3 := mul_le_mul_of_nonneg_left h2
    (show 0 ≤ chordSlope β by unfold chordSlope;linarith only [hu])
  have h4 := mul_le_mul_of_nonneg_right hu
    (show 0 ≤ q^2*(1+β*q/3) by positivity)
  unfold chordSlope at h3 ⊢
  linarith only [h1,h3,h4,show 0 ≤ q^2*(1+β*q/3) by positivity]

theorem anchor11_chord (hb : 0 < β) (hu : β ≤ 1/4)
    (hp : 0 < p) (hq : 0 < q) (h9 : q ≤ 9) (hr : 0 < r)
    (hs : 1-exp (-(β*q)) = r*(exp (β*p)-1))
    (hc : chordF β q + r^2 / chordF β p ≤ (1+r)^2) :
    p*(exp q - exp (β*q)) ≤ 2*q+1.1*q^2 := by
  have h1 := (mul_le_mul_of_nonneg_left (anchor11_chord_raw hb hu hp hr hs hc)
    (exp_pos (β*q)).le).trans (anchor11_chord_scale hb hu hq h9)
  have h2 : exp (β*q)*chordF β q = exp q*chordR (β*q) := by
    rw [chordF,←mul_assoc,←exp_add,show β*q+(1-β)*q=q by ring]
  have h3 := mul_le_mul_of_nonneg_left (chordR_lower (mul_pos hb hq))
    (mul_pos hp (exp_pos q)).le
  apply le_of_mul_le_mul_right _ (show 0 < 1+β*q/3 by positivity)
  linarith only [h1,congrArg (fun t : ℝ => p*t) h2,h3,
    mul_pos (mul_pos hp (exp_pos (β*q))) (mul_pos hb hq)]

end Selection
