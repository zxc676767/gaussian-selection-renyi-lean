import Triad11Odds

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open Profiles

variable {β p q r : ℝ}

set_option maxHeartbeats 500000 in
theorem triad11_reduced_r (hb : 0 < β) (hu : β ≤ 1/4)
    (hp : 1.35 ≤ p) (hq : 0 < q) (hr : 0 < r)
    (hstat : 1-exp (-(β*q)) = r*(exp (β*p)-1))
    (hch : chordF β q ≤ (1+r)^2) :
    r*p*(1+0.675*β)*(1+β*q/2) ≤ q ∧ β*q ≤ 1 := by
  have hp0 : 0 < p := by linarith only [hp]
  have h1 : β*p*(1+0.675*β) ≤ exp (β*p)-1 := by
    linarith only [(profile_tiny_exp (mul_pos hb hp0)).1,
      mul_nonneg (sub_nonneg.mpr hp) (mul_pos (pow_pos hb 2) hp0).le]
  have h2 := triad11_decay_cap (mul_pos hb hq)
  rw [hstat] at h2
  have h3 : r*p*(1+0.675*β)*(1+β*q/2) ≤ q := by
    apply le_of_mul_le_mul_left _ hb
    linarith only [h2,mul_le_mul_of_nonneg_left h1
      (show 0 ≤ r*(1+β*q/2) by positivity)]
  refine ⟨h3,?_⟩
  have h4 : exp ((1-β)*q/2) ≤ 1+r := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [← exp_nat_mul,show (↑(2:ℕ):ℝ)*((1-β)*q/2) = (1-β)*q by push_cast;ring]
    apply le_trans _ hch
    exact le_mul_of_one_le_right (exp_pos _).le
      (by linarith only [chordR_lower (mul_pos hb hq),mul_pos hb hq])
  have h5 : 3*q/8 + (3*q/8)^2/2 ≤ r := by
    have hh : 3*q/8 ≤ (1-β)*q/2 := by linarith only [mul_le_mul_of_nonneg_right hu hq.le]
    linarith only [h4,(exp_le_exp.mpr hh),(profile_tiny_exp (show 0 < 3*q/8 by positivity)).1]
  by_contra! h
  have h6 : (1+0.675*β)*(1+β*q/2) ≥ 1.5 := by
    linarith only [mul_nonneg hb.le (mul_pos hb hq).le,hb,h]
  have h7 : r*1.35*1.5 ≤ q :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hp hr.le) h6 (by norm_num) (by positivity)).trans
      (by linarith only [h3])
  have h8 : 4 < q := by linarith only [h,mul_le_mul_of_nonneg_right hu hq.le]
  linarith only [h5,h7,hq,mul_lt_mul_of_pos_right h8 hq]

theorem triad11_r_lower (hb : 0 < β) (hu : β ≤ 1/4) (hq : 0 < q)
    (hr : 0 < r) (hch : chordF β q ≤ (1+r)^2) (hz : β*q ≤ 1) :
    (1-9*β/13)*q/2*(1+(1-β)*q/4) ≤ r := by
  have h0 := mul_pos hb hq
  have h1 : (1+2*(β*q)/13)^2 ≤ chordR (β*q) := by
    linarith only [h0,chordR_lower h0,mul_le_mul_of_nonneg_right hz h0.le]
  have ha := show 0 < (1-β)*q/2 from div_pos
    (mul_pos (by linarith only [hu]) hq) (by norm_num)
  have h2 : exp ((1-β)*q/2)*(1+2*(β*q)/13) ≤ 1+r := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,← exp_nat_mul,show (↑(2:ℕ):ℝ)*((1-β)*q/2) = (1-β)*q by push_cast;ring]
    exact (mul_le_mul_of_nonneg_left h1 (exp_pos _).le).trans hch
  have h3 := mul_le_mul_of_nonneg_right (profile_tiny_exp ha).1
    (show 0 ≤ 1+2*(β*q)/13 by positivity)
  linarith only [h2,h3,mul_pos ha h0,mul_pos (pow_pos ha 2) h0]

end Selection
