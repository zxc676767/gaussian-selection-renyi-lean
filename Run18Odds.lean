import Rank8Exceptions
import ThresholdGaussian
import ThresholdSecant
import Mathlib.Data.Real.Pi.Bounds

/-! The bottom of the two-label odds rate controls an exceptional
maximizer even when the highest two masses coincide. -/
noncomputable section
open Real SharpGap Set
namespace Selection

def peak18Floor := 2 / √π

theorem peak18_floor_pos : 0 < peak18Floor := by unfold peak18Floor; positivity

theorem peak18_odds {d : ℝ} (hd : 0 ≤ d) : peak18Floor ≤ gaussianOddsRate d := by
  rcases hd.eq_or_lt with he|he
  · subst d
    simp [gaussianOddsRate,peak18Floor]
  rw [gaussianOddsRate,if_neg he.ne',le_div_iff₀ he]
  rcases le_total d (9/2) with hu|hu
  · apply le_trans _ (gaussian_odds_cubic hd hu)
    unfold peak18Floor cubic
    have hs := mul_nonneg (show 0 ≤ d*(2/√π) by positivity)
      (show 0 ≤ 11*d^2/600 by positivity)
    linarith only [hs]
  apply le_trans _ (gaussian_odds_long hu)
  have hl : peak18Floor ≤ 6/5 := by
    unfold peak18Floor
    rw [div_le_iff₀ (by positivity : 0 < √π)]
    have h : (5:ℝ)/3 ≤ √π := (le_sqrt (by norm_num) pi_pos.le).mpr
      (by linarith only [pi_gt_three])
    linarith only [h]
  nlinarith only [mul_le_mul_of_nonneg_right hl hd,sq_nonneg (d-12/5)]

def peak18Radius (b : ℝ) :=
  max (3*peak18Floor + 1/(b*peak18Floor)) (4/√b)

theorem peak18_side {b u v : ℝ} (hb : 0 < b) (hu : 0 < u) (hv : 0 < v)
    (h : (v-u)*(3*b*u*v-1) ≤ 0) :
    3*v+1/(b*v) ≤ 3*u+1/(b*u) := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < b*u*v by positivity)
  have h1 : (1/(b*v))*(b*u*v) = u := by field_simp;ring
  have h2 : (1/(b*u))*(b*u*v) = v := by field_simp
  rw [add_mul,add_mul,h1,h2]
  linarith only [h]

theorem peak18_radius {b u s : ℝ} (hb : 0 < b) (hu : peak18Floor ≤ u)
    (hs : s ≤ 3*u) (ht : s ≤ 3/√b) :
    s + 1/(b*u) ≤ peak18Radius b := by
  have h0 := peak18_floor_pos
  have hp := h0.trans_le hu
  let w := 1/√b
  have hw : 0 < w := by unfold w; positivity
  have he : 1/(b*w) = 1/√b := by
    have ht' : b*w = √b := by
      change b*(1/√b) = √b
      rw [←mul_div_assoc,mul_one,div_eq_iff (sqrt_pos.mpr hb).ne',mul_self_sqrt hb.le]
    rw [ht']
  have hf : 3*w + 1/(b*w) = 4/√b := by rw [he];unfold w;ring
  rcases le_total w u with hl|hl
  · apply le_max_of_le_right
    rw [←hf]
    exact add_le_add (by simpa only [w,mul_one_div] using ht)
      (one_div_le_one_div_of_le (mul_pos hb hw) (mul_le_mul_of_nonneg_left hl hb.le))
  apply le_trans (add_le_add_right hs _)
  rcases le_total (3*b*peak18Floor*u) 1 with hr|hr
  · exact le_max_of_le_left (peak18_side hb h0 hp
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) (sub_nonpos.mpr hr)))
  apply le_max_of_le_right
  rw [←hf]
  have hr' : 1 ≤ 3*b*w*u := hr.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hu.trans hl) (by positivity)) hp.le)
  exact peak18_side hb hw hp
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hl) (sub_nonneg.mpr hr'))

end Selection

