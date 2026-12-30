import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A rational minorant valid for both signs of the argument. -/
noncomputable section
open Real Set
namespace SharpGap

def num (x : ℝ) := x^3 + 9*x^2 + 36*x + 60
def den (x : ℝ) := 3*x^2 - 24*x + 60
def scaled (x : ℝ) := exp (-x) * (num x / den x)

theorem den_pos (x : ℝ) : 0 < den x := by
  unfold den
  nlinarith [sq_nonneg (x-4)]

theorem scaled_deriv (x : ℝ) :
    HasDerivAt scaled (-(3*x^5)*exp (-x) / den x ^ 2) x := by
  have hi := hasDerivAt_id' x
  have hp : HasDerivAt num (3*x^2 + 18*x + 36) x := by
    convert ((((hi.pow 3).add ((hi.pow 2).const_mul 9)).add (hi.const_mul 36)).add_const 60)
      using 1
    norm_num
    ring
  have hq : HasDerivAt den (6*x-24) x := by
    convert ((((hi.pow 2).const_mul 3).sub (hi.const_mul 24)).add_const 60) using 1
    norm_num
    ring
  convert hi.neg.exp.mul (hp.div hq (den_pos x).ne') using 1
  field_simp [(den_pos x).ne']
  unfold den num
  ring

theorem scaled_le_one (x : ℝ) : scaled x ≤ 1 := by
  have hc : Continuous scaled :=
    continuous_iff_continuousAt.mpr fun y => (scaled_deriv y).continuousAt
  have hz : scaled 0 = 1 := by norm_num [scaled, num, den]
  rw [← hz]
  rcases lt_trichotomy x 0 with hn|h|hp
  · have hm : StrictMonoOn scaled (Iic 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Iic _) hc.continuousOn ?_
      intro y hy
      rw [interior_Iic, mem_Iio] at hy
      rw [(scaled_deriv y).deriv]
      have ht : 0 < -(3*y^5) := by
        rw [show -(3*y^5) = 3*(-y)^5 from by ring]
        have := neg_pos.mpr hy
        positivity
      exact div_pos (mul_pos ht (exp_pos _)) (pow_pos (den_pos y) _)
    exact (hm hn.le (mem_Iic.mpr le_rfl) hn).le
  · exact le_of_eq (congrArg scaled h)
  have hm : StrictAntiOn scaled (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici _) hc.continuousOn ?_
    intro y hy
    rw [interior_Ici, mem_Ioi] at hy
    rw [(scaled_deriv y).deriv, neg_mul, neg_div]
    exact neg_lt_zero.mpr (div_pos (by positivity) (pow_pos (den_pos y) _))
  exact (hm (mem_Ici.mpr le_rfl) hp.le hp).le

theorem pade_exp (x : ℝ) : num x / den x ≤ exp x := by
  have hs := scaled_le_one x
  rwa [scaled, exp_neg, inv_mul_eq_div, div_le_iff₀ (exp_pos x), one_mul] at hs

end SharpGap
