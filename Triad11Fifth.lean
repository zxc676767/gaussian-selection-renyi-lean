import Triad11Kernel
import ScoreHigher

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open MeasureTheory

variable {n : ℕ} {u : Fin n → ℝ}

theorem triad11_GD (x : ℝ) :
    HasDerivAt (deriv sharp10G)
      (6*(deriv (deriv gaussianOmega) x)^2 - 4*(2*millsV x-1)*sharp10G x -
        (millsL x+gaussianOmega x)*deriv sharp10G x) x := by
  have hv : HasDerivAt millsV (deriv (deriv gaussianOmega) x) x := by
    rw [(gaussianOmega_second x).deriv]
    exact millsV_deriv x
  have hw : HasDerivAt gaussianOmega (millsV x-1) x := by
    convert gaussianOmega_deriv x using 1
    unfold millsV millsL
    ring
  have hd : HasDerivAt (deriv (deriv gaussianOmega)) (-sharp10G x) x := by
    rw [sharp10G_eq]
    convert gaussianOmega_third x using 1
    ring
  have hG := (sharp10G_deriv x).differentiableAt.hasDerivAt
  have e : deriv sharp10G = fun t => 3*(2*millsV t-1)*deriv (deriv gaussianOmega) t -
      (millsL t+gaussianOmega t)*sharp10G t := funext fun t => (sharp10G_deriv t).deriv
  conv => arg 1; rw [e]
  convert (((((hv.const_mul 2).sub_const 1).const_mul 3).mul hd).sub
    (((millsL_deriv x).add hw).mul hG)) using 1
  ring

def triad11J3 (J : ℝ → ℝ) := deriv (deriv (deriv J))
def triad11J4 (J : ℝ → ℝ) := deriv (triad11J3 J)
def triad11J5 (J : ℝ → ℝ) := deriv (triad11J4 J)

theorem triad11_fourth (hp : Law u) (v : Fin n → ℝ) (y : ℝ) :
    Integrable (fun x => sharp10G (supportMax hp v x-y)) (gaussianSpace n) ∧
      HasDerivAt (triad11J3 (gaussianJ u v))
        (∫ x, sharp10G (supportMax hp v x-y) ∂gaussianSpace n) y := by
  have h := mixtureLoss_third (supportMax_meas hp v) (supportMax_integrable hp v)
    (maxLoss_integrable hp v) gaussianOmega_affine_bound
  have he : triad11J3 (gaussianJ u v) =
      fun t => ∫ x, deriv (deriv gaussianOmega) (supportMax hp v x-t) ∂gaussianSpace n := by
    unfold triad11J3
    rw [gaussianJ_loss hp]
    exact funext fun t => (h t).2.deriv
  rw [he]
  refine mixture_shift_deriv (supportMax_meas hp v) (supportMax_integrable hp v)
    (g := sharp10G) (C := 2) (fun t => (h t).1) ?_ ?_ ?_ y
  · intro t
    rw [sharp10G_eq]
    convert gaussianOmega_third t using 1
    ring
  · exact continuous_iff_continuousAt.mpr fun t => (sharp10G_deriv t).continuousAt
  · intro t
    rw [Real.norm_eq_abs]
    linarith only [triad11_G_size t,abs_nonneg t]

theorem triad11_fifth (hp : Law u) (v : Fin n → ℝ) (y : ℝ) :
    Integrable (fun x => -deriv sharp10G (supportMax hp v x-y)) (gaussianSpace n) ∧
      HasDerivAt (triad11J4 (gaussianJ u v))
        (∫ x, -deriv sharp10G (supportMax hp v x-y) ∂gaussianSpace n) y := by
  have he : triad11J4 (gaussianJ u v) =
      fun t => ∫ x, sharp10G (supportMax hp v x-t) ∂gaussianSpace n :=
    funext fun t => (triad11_fourth hp v t).2.deriv
  rw [he]
  refine mixture_shift_deriv (supportMax_meas hp v) (supportMax_integrable hp v)
    (g := fun t => -deriv sharp10G t) (C := 5) (fun t => (triad11_fourth hp v t).1) ?_ ?_ ?_ y
  · intro t
    rw [neg_neg]
    exact (sharp10G_deriv t).differentiableAt.hasDerivAt
  · exact (continuous_iff_continuousAt.mpr fun t => (triad11_GD t).continuousAt).neg
  · intro t
    rw [norm_neg,Real.norm_eq_abs]
    exact triad11_GD_size t

end Selection
