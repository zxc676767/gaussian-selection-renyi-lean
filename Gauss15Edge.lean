import Gauss15Phi

noncomputable section
open Complex
namespace Selection

def gauss15R (a b : ℂ) := exp (-(a^2)/4) *
  gauss15φ ((2*b-a)/(Real.sqrt 6:ℂ))/(2*(Real.sqrt Real.pi:ℂ)*(Real.sqrt 6:ℂ))

def gauss15Slope (a b u v : ℂ) :=
  -(a*u)/2*gauss15Edge a b+(2*v-u)*gauss15R a b

theorem gauss15_cdf_cont : Continuous gauss15Φ :=
  continuous_iff_continuousAt.mpr fun z => (gauss15_cdf z).continuousAt

theorem gauss15_edge_cont : Continuous (Function.uncurry gauss15Edge) := by
  have h := gauss15_cdf_cont
  unfold Function.uncurry gauss15Edge
  fun_prop

theorem gauss15_r_cont : Continuous (Function.uncurry gauss15R) := by
  unfold Function.uncurry gauss15R gauss15φ
  fun_prop

theorem gauss15_r_swap (a b : ℂ) : gauss15R a b = gauss15R b a := by
  have h : (Real.sqrt 6:ℂ)^2 = 6 := by
    rw [←ofReal_pow,Real.sq_sqrt (by norm_num),ofReal_ofNat]
  have he : -(a^2)/4 + -(((2*b-a)/(Real.sqrt 6:ℂ))^2)/2 =
      -(b^2)/4 + -(((2*a-b)/(Real.sqrt 6:ℂ))^2)/2 := by
    rw [div_pow,div_pow,h]
    ring
  unfold gauss15R gauss15φ
  rw [mul_left_comm (exp _) _ (exp _),←exp_add,he,exp_add,mul_left_comm]

set_option maxHeartbeats 600000 in
theorem gauss15_edge_deriv {a b : ℂ → ℂ} {u v z : ℂ}
    (ha : HasDerivAt a u z) (hb : HasDerivAt b v z) :
    HasDerivAt (fun s => gauss15Edge (a s) (b s)) (gauss15Slope (a z) (b z) u v) z := by
  have hd := (gauss15_cdf _).comp z (((hb.const_mul (2:ℂ)).sub ha).div_const
    (Real.sqrt 6:ℂ))
  have h := (((ha.pow 2).neg.div_const 4).cexp).mul
    (hd.div_const (2*(Real.sqrt Real.pi:ℂ)))
  convert h using 1
  unfold gauss15Slope gauss15Edge gauss15R
  push_cast
  simp only [Function.comp_apply,div_eq_mul_inv,mul_inv_rev]
  ring

end Selection
