import NonregularTest
import NonregularCancel
import Full10Closed

noncomputable section
open Real Set Profiles
namespace Selection

variable {β p q x y d m A B r : ℝ}

theorem inter11_square (hr : 0 < r) : (1+r)^2 ≤ exp (2*r) := by
  rw [two_mul, exp_add, ← sq]
  exact pow_le_pow_left₀ (by linarith only [hr]) (by linarith only [add_one_le_exp r]) _

theorem inter11_short (hβ : β ≤ 0.10) (hq : 0 < q) (hr : 0 < r) (hg : 12*r ≤ q) :
    (1+r)^2*(1+0.6*q) < exp ((1-β)*q) := by
  have hw : 1+0.6*q ≤ exp (0.6*q) := by linarith only [add_one_le_exp (0.6*q)]
  refine lt_of_le_of_lt (mul_le_mul (inter11_square hr) hw (by positivity) (exp_pos _).le) ?_
  rw [← exp_add,exp_lt_exp]
  linarith only [hq,hg,mul_le_mul_of_nonneg_right hβ hq.le]

theorem inter11_long (hβ : β ≤ 0.10) (hq : 1 ≤ q) (hr : 0 < r)
    (hg : (q ≤ 4 → 12*r ≤ q) ∧ (q ≤ 7 → r ≤ 1) ∧ (q ≤ 10.5 → r ≤ 4))
    (hc : r ≤ 16 ∨ 0.57*r ≤ q) :
    (1+r)^2*2 < exp ((1-β)*q) := by
  have hq0 := zero_lt_one.trans_le hq
  rcases le_total q 4 with h4 | h4
  · have h2 : 2 ≤ exp (0.7) := (log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)).mp
      (by linarith only [log_two_lt_d9])
    refine lt_of_le_of_lt (mul_le_mul (inter11_square hr) h2 (by norm_num) (exp_pos _).le) ?_
    rw [← exp_add,exp_lt_exp]
    linarith only [hq,hg.1 h4,mul_le_mul_of_nonneg_right hβ hq0.le]
  have hq' : 3*q/4 ≤ (1-β)*q := by linarith only [hq,mul_le_mul_of_nonneg_right hβ hq0.le]
  have hh := (nonreg_reduced hq0 hr hg hc).trans_le
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hq') (by norm_num))
  have hw : 4 ≤ √(1+11*q) := (Real.le_sqrt (by norm_num) (by positivity)).mpr
    (by linarith only [h4])
  linarith only [hh,mul_le_mul_of_nonneg_left hw (sq_nonneg (1+r))]

theorem inter11_huge (hβ : β ≤ 0.10) (hq : 16 ≤ q)
    (hr : 0 < r) (hrq : r ≤ 100*q) (hpr : p*r ≤ q) :
    2 * ((1+r)^2-r^2*(1-p)) < exp ((1-β)*q) := by
  have hq0 : 0 < q := by linarith only [hq]
  have h12 : (100000:ℝ) ≤ exp 12 := by
    rw [show (12:ℝ) = 12*1 by ring, show (12:ℝ) = ↑(12:ℕ) by norm_num,exp_nat_mul]
    exact (show (100000:ℝ) ≤ (8/3)^12 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _)
  have h16 : q/16 ≤ exp (q/16-1) := by linarith only [add_one_le_exp (q/16-1)]
  have hu := mul_le_mul h12 (pow_le_pow_left₀ (by positivity) h16 2)
    (sq_nonneg _) (exp_pos _).le
  rw [sq (exp _),← exp_add,← exp_add] at hu
  refine lt_of_lt_of_le ?_ (hu.trans (exp_le_exp.mpr ?_))
  · linarith only [mul_le_mul_of_nonneg_right hpr hr.le,
      mul_le_mul_of_nonneg_right hrq hq0.le, hrq, mul_le_mul_of_nonneg_right hq hq0.le,hq]
  linarith only [hq,mul_le_mul_of_nonneg_right hβ hq0.le]

theorem inter11_scalar (hb : 0 < β) (hβ : β ≤ 0.10) (hp : 0 < p) (hq : 0 < q)
    (hx : 0 < x) (hy : 0 < y) (hd : 0 < d) (hm : m = 1 ∨ 2 ≤ m)
    (ha : 3.75 ≤ x+y) (hgap : q ≤ 10.5 → y ≤ 3 ∧ 5*y-y^2/2 ≤ q)
    (hpr : p*(y/x) ≤ q) (hB : 0 ≤ B)
    (hprefix : 0.57*(y/x) ≤ q ∨ (p ≤ 0.57 ∧ d/chordR (β*p) ≤ B))
    (hbig : m = 1 → 16 < y/x → 16 ≤ q ∧ y/x ≤ 100*q)
    (hA : d ≤ 2*m*A) (hAs : q ≤ 1 → d ≤ (1+0.6*q)*m*A) :
    (1+y/x)^2*d/m < exp ((1-β)*q)*A + (y/x)^2*exp (-((1-β)*p))*B := by
  have hm0 : 0 < m := by rcases hm with h|h <;> linarith only [h]
  have hA0 := pos_of_mul_pos_right (hd.trans_le hA) (by positivity)
  have hr := div_pos hy hx
  have hb' : β ≤ 1/4 := by linarith only [hβ]
  by_cases hc : y/x ≤ 16 ∨ 0.57*(y/x) ≤ q
  · have hg := ratioGeometry hy hx ha hgap
    refine lt_of_lt_of_le ?_ (le_add_of_nonneg_right (by positivity))
    rw [div_lt_iff₀ hm0]
    rcases le_total q 1 with h1|h1
    · have hl := inter11_short hβ hq hr (hg.1 (by linarith only [h1]))
      linarith only [mul_le_mul_of_nonneg_left (hAs h1) (sq_nonneg (1+y/x)),
        mul_lt_mul_of_pos_right hl (mul_pos hm0 hA0)]
    have hl := inter11_long hβ h1 hr hg hc
    linarith only [mul_le_mul_of_nonneg_left hA (sq_nonneg (1+y/x)),
      mul_lt_mul_of_pos_right hl (mul_pos hm0 hA0)]
  push_neg at hc
  obtain ⟨hp',hB'⟩ := hprefix.resolve_left (not_le.mpr hc.2)
  rcases hm with hm|hm
  · obtain ⟨hq16,hrq⟩ := hbig hm hc.1
    have hlarge := inter11_huge hβ hq16 hr hrq hpr
    have hh := nonreg_left_small hb hb' hp hd hB'
    rw [hm,div_one]
    rw [hm,mul_one] at hA
    linarith only [mul_lt_mul_of_pos_right hlarge hd,
      mul_le_mul_of_nonneg_left hA (exp_pos ((1-β)*q)).le,
      mul_le_mul_of_nonneg_left hh (sq_nonneg (y/x))]
  refine lt_of_le_of_lt (div_le_div_of_nonneg_left (by positivity)
    (by norm_num : (0:ℝ) < 2) hm) ?_
  exact lt_of_lt_of_le (nonreg_left hp hb hb' hd hp' hc.1 hB')
    (le_add_of_nonneg_left (by positivity))

end Selection
