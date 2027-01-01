import Gauss15Tilt
import Gauss15RealEdge
import Gauss15Ratio
import Gauss15Mass

noncomputable section
open Complex
namespace Selection

def gauss15Charge (a b : ℂ) : ℝ :=
  (a.im^2 + b.im^2 + (b.im-a.im)^2)/6

theorem gauss15_charge_swap (a b : ℂ) : gauss15Charge a b = gauss15Charge b a := by
  unfold gauss15Charge
  ring

theorem gauss15_edge_tilt (a b : ℂ) :
    ‖gauss15Edge a b‖ ≤ Real.exp (gauss15Charge a b)*tri8Weight a.re b.re := by
  let z := (2*b-a)/(Real.sqrt 6:ℂ)
  have hr : z.re = (2*b.re-a.re)/Real.sqrt 6 := by
    unfold z
    rw [div_ofReal_re,sub_re,mul_re]
    norm_num
  have hi : z.im = (2*b.im-a.im)/Real.sqrt 6 := by
    unfold z
    rw [div_ofReal_im,sub_im,mul_im]
    norm_num
  have he : (-(a^2)/4).re+z.im^2/2 = gauss15Charge a b + -(a.re^2)/4 := by
    rw [div_ofNat_re,neg_re,pow_two,mul_re,hi,div_pow,Real.sq_sqrt (by norm_num),gauss15Charge]
    ring
  unfold gauss15Edge tri8Weight
  rw [norm_mul,gauss15_norm_exp,norm_div,norm_mul,Complex.norm_ofNat,norm_real,Real.norm_eq_abs,
    _root_.abs_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (gauss15_tilt z) (by positivity))
    (Real.exp_pos _).le).trans_eq ?_
  rw [hr,←mul_div_assoc,mul_left_comm (Real.exp _) (gaussianPhi _) _,←Real.exp_add,he,Real.exp_add]
  ring

def gauss15Scale (a b : ℂ) := Real.exp (gauss15Charge a b)*tri8Prob a.re b.re

theorem gauss15_scale_pos (a b : ℂ) : 0 < gauss15Scale a b := by
  rw [gauss15Scale,←tri8_mass_eval]
  exact mul_pos (Real.exp_pos _) (tri8_mass_pos _ _)

theorem gauss15_scale_swap (a b : ℂ) : gauss15Scale a b = gauss15Scale b a := by
  have e := gauss15_p_swap a.re b.re
  rw [gauss15_p_real,gauss15_p_real,ofReal_inj] at e
  rw [gauss15Scale,gauss15Scale,gauss15_charge_swap,e]

theorem gauss15_edge_scale {a b : ℂ} (h : Gauss15Zone a b) :
    0.075*‖gauss15Edge a b‖ ≤ gauss15Scale a b := by
  have h1 := mul_le_mul_of_nonneg_left (gauss15_real_cmp a.re b.re h.1)
    (Real.exp_pos (gauss15Charge a b)).le
  unfold gauss15Scale
  linarith only [h1,gauss15_edge_tilt a b]

theorem gauss15_pair_scale {a b : ℂ} (h : Gauss15Zone a b) :
    3*(‖gauss15Edge a b‖+‖gauss15Edge b a‖) ≤ 80*gauss15Scale a b := by
  have h1 := gauss15_edge_scale h
  have h2 := gauss15_edge_scale (gauss15_zone_swap h)
  rw [gauss15_scale_swap b a] at h2
  linarith only [h1,h2]

def Gauss15Lower : Prop := ∀ a b, Gauss15Zone a b →
  gauss15Scale a b/12 < ‖gauss15P a b‖

theorem Gauss15Lower.ratio (h : Gauss15Lower) : Gauss15Ratio := by
  intro a b hz
  linarith only [gauss15_pair_scale hz,h a b hz]

end Selection