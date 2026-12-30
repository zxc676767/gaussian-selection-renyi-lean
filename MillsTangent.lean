import MillsDeterminant

noncomputable section
open Real Set
namespace Selection

def millsSlope (x : ℝ) := 2*millsL x - gaussianOmega x * millsQ x / millsV x

theorem millsQ_deriv (x : ℝ) :
    HasDerivAt millsQ (millsSlope x * millsV x) x := by
  convert ((millsL_deriv x).pow 2).sub (millsV_deriv x) using 1
  unfold millsSlope
  rw [sub_mul,div_mul_cancel₀ _ (millsV_pos x).ne']
  ring

theorem millsSlope_deriv (x : ℝ) :
    HasDerivAt millsSlope (millsB x / (millsV x)^2) x := by
  have hd := ((millsL_deriv x).const_mul 2).sub
    (((gaussianOmega_deriv x).mul (((millsL_deriv x).pow 2).sub
      (millsV_deriv x))).div (millsV_deriv x) (millsV_pos x).ne')
  convert hd using 1
  rw [div_eq_iff (pow_ne_zero 2 (millsV_pos x).ne'), sub_mul,
    div_mul_cancel₀ _ (pow_ne_zero 2 (millsV_pos x).ne')]
  unfold millsB barrierB millsQ millsV millsL
  ring

theorem millsSlope_strict : StrictMono millsSlope := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(millsSlope_deriv x).deriv]
  exact div_pos (millsB_pos x) (pow_pos (millsV_pos x) 2)

theorem millsQ_tangent {x y : ℝ} (hy : y < x) :
    millsSlope x * (millsL y - millsL x) < millsQ y - millsQ x := by
  have hanti : StrictAntiOn (fun t => millsQ t - millsSlope x * millsL t) (Iic x) := by
    apply strictAntiOn_of_deriv_neg (convex_Iic _)
    · intro t _
      exact ((millsQ_deriv t).sub ((millsL_deriv t).const_mul (millsSlope x))).continuousAt.continuousWithinAt
    intro t ht
    rw [interior_Iic,mem_Iio] at ht
    rw [((millsQ_deriv t).sub ((millsL_deriv t).const_mul (millsSlope x))).deriv]
    exact sub_neg.mpr (mul_lt_mul_of_pos_right (millsSlope_strict ht) (millsV_pos t))
  have h : millsQ x - millsSlope x * millsL x < millsQ y - millsSlope x * millsL y :=
    hanti (mem_Iic.mpr hy.le) (mem_Iic.mpr le_rfl) hy
  linarith

end Selection
