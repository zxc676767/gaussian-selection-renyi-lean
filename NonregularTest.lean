import NonregularExp
import NonregularGeometry
import ChordRatio

/-! Strict defect inequality for a nonregular endpoint.
All exponential estimates, including the unbounded branch, are exact. -/
noncomputable section
open Real Set
namespace Profiles

theorem nonreg_large {q r : ℝ} (hq : 10.5 ≤ q) (hr : 0 < r)
    (hc : r ≤ 16 ∨ 0.57*r ≤ q) :
    (1+r)^2 * √(1+11*q) < 2 * exp (3*q/4) := by
  have hp : 0 < q := by linarith
  have hr' : 1+r ≤ 1.86*q := by rcases hc with h|h <;> linarith
  have hw : √(1+11*q) ≤ 1.1*q := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by linarith, by nlinarith [mul_nonneg (sub_nonneg.mpr hq) hp.le]⟩
  have h := mul_le_mul (pow_le_pow_left₀ (by positivity) hr' 2)
    hw (sqrt_nonneg _) (by positivity)
  exact lt_of_le_of_lt (h.trans (by linarith [pow_pos hp 3] :
    (1.86*q)^2 * (1.1*q) ≤ 4*q^3)) (nonreg_cubic hq)

theorem nonreg_reduced {q r : ℝ} (hq : 0 < q) (hr : 0 < r)
    (hg : (q ≤ 4 → 12*r ≤ q) ∧ (q ≤ 7 → r ≤ 1) ∧ (q ≤ 10.5 → r ≤ 4))
    (hc : r ≤ 16 ∨ 0.57*r ≤ q) :
    (1+r)^2 * √(1+11*q) < 2 * exp (3*q/4) := by
  rcases le_total q 4 with h4|h4
  · exact nonreg_first hq hr (hg.1 h4)
  rcases le_total q 7 with h7|h7
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (show (1+r)^2 ≤ 4 by nlinarith [hg.2.1 h7]) (sqrt_nonneg _)) (nonreg_four h4)
  rcases le_total q 10.5 with h10|h10
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (show (1+r)^2 ≤ 25 by nlinarith [hg.2.2 h10]) (sqrt_nonneg _)) (nonreg_seven h7)
  exact nonreg_large h10 hr hc

theorem nonreg_left {p β r d B : ℝ} (hp : 0 < p) (hb : 0 < β) (hb' : β ≤ 1/4)
    (hd : 0 < d) (hp' : p ≤ 0.57) (hr : 16 < r) (hB : d/chordR (β*p) ≤ B) :
    (1+r)^2*d/2 < r^2 * exp (-((1-β)*p)) * B := by
  have hz := mul_pos hb hp
  have hs : β*p ≤ 2 := by nlinarith
  have h0 : exp (-(β*p)) ≤ 1 - β*p/3 := by
    rw [exp_neg, ← one_div, div_le_iff₀ (exp_pos _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp (β*p)) (by linarith : 0 ≤ 1-β*p/3))
    nlinarith
  have h1 : d * exp (-(β*p)) ≤ B := by
    refine le_trans ?_ hB
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left
      (h0.trans (chordR_inv_lower hz)) hd.le
  have h2 : 289/512 < exp (-p) :=
    exp_back_test.trans_le (exp_le_exp.mpr (by linarith))
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h1
    (mul_nonneg (sq_nonneg r) (exp_pos _).le))
  rw [show r^2*exp (-((1-β)*p))*(d*exp (-(β*p))) = r^2 * exp (-p)*d by
    rw [mul_assoc, mul_left_comm (exp _), ← exp_add, show -((1-β)*p) + -(β*p) = -p by ring]
    ring]
  have hw := pow_le_pow_left₀ (show 0 ≤ 1+r by linarith)
    (show 1+r ≤ 17*r/16 by linarith) 2
  have ha := mul_lt_mul_of_pos_left h2 (show 0 < r^2 by positivity)
  rw [mul_div_right_comm]
  exact mul_lt_mul_of_pos_right (by linarith) hd


theorem nonreg_defect {β x y p q A B d m : ℝ}
    (hb : 0 < β) (hb' : β ≤ 1/4) (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hy : 0 < y)
    (hd : 0 < d) (hm : 2 ≤ m)
    (ha : 3.75 ≤ x+y) (hgap : q ≤ 10.5 → y ≤ 3 ∧ 5*y-y^2/2 ≤ q)
    (hA : d/√(1+11*q) ≤ A) (hB : 0 ≤ B)
    (hprefix : 0.57*(y/x) ≤ q ∨ (p ≤ 0.57 ∧ d/chordR (β*p) ≤ B)) :
    (1+y/x)^2*d/m < exp ((1-β)*q) * A + (y/x)^2 * exp (-((1-β)*p)) * B := by
  have hr := div_pos hy hx
  have hs : 0 < √(1+11*q) := by positivity
  have hpos := lt_of_lt_of_le (div_pos hd hs) hA
  refine lt_of_le_of_lt (div_le_div_of_nonneg_left (by positivity)
    (by norm_num : (0:ℝ) < 2) hm) ?_
  by_cases hc : y/x ≤ 16 ∨ 0.57*(y/x) ≤ q
  · have hq' : 3*q/4 ≤ (1-β)*q := by nlinarith
    have hh := (nonreg_reduced hq hr (ratioGeometry hy hx ha hgap) hc).trans_le
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hq') (by norm_num))
    refine lt_of_lt_of_le ?_ (le_add_of_nonneg_right (by positivity))
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hA (exp_pos _).le)
    rw [← mul_div_assoc, lt_div_iff₀ hs]
    linarith [mul_lt_mul_of_pos_right hh hd]
  push_neg at hc
  obtain ⟨hp',hB'⟩ := hprefix.resolve_left (not_le.mpr hc.2)
  exact lt_of_lt_of_le (nonreg_left hp hb hb' hd hp' hc.1 hB')
    (le_add_of_nonneg_left (by positivity))

end Profiles
