import Gauss15Vertical
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
open Metric Set
namespace Selection

def upper17Cap (z : ℂ) := scoreNormalConst * Real.exp ((‖z‖+2)^2/2)

theorem upper17_cap_pos (z : ℂ) : 0 < upper17Cap z :=
  mul_pos scoreNormalConst_pos (Real.exp_pos _)

theorem upper17_dens (t : ℝ) (w : ℂ) :
    HasDerivAt (fun x : ℂ => gauss15φ (t+x)) (-(t+w)*gauss15φ (t+w)) w := by
  simpa only [mul_one,Function.comp_def] using
    (gauss15_density (t+w)).comp w ((hasDerivAt_id' w).const_add (t:ℂ))

theorem upper17_cauchy (t : ℝ) {z w : ℂ} (hw : dist w z ≤ 1) :
    ‖-(t+w)*gauss15φ (t+w)‖ ≤ upper17Cap z := by
  have hd : Differentiable ℂ (fun x : ℂ => gauss15φ (t+x)) :=
    fun x => (upper17_dens t x).differentiableAt
  have h : ∀ x ∈ sphere w 1, ‖gauss15φ (t+x)‖ ≤ upper17Cap z := by
    intro x hx
    apply (gauss15_density_bound _).trans
    apply mul_le_mul_of_nonneg_left _ scoreNormalConst_pos.le
    apply Real.exp_le_exp.mpr
    simp only [Complex.add_im,Complex.ofReal_im,zero_add]
    have hb : |x.im| ≤ ‖z‖+2 := by
      have ht : |x.im| ≤ ‖x‖ := Complex.abs_im_le_abs _
      have he := mem_sphere.mp hx
      linarith only [ht,dist_triangle x w z,he,hw,dist_triangle x z 0,dist_zero_right x,
        dist_zero_right z]
    exact div_le_div_of_nonneg_right (by rw [←sq_abs]; gcongr) (by norm_num)
  have hh := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (c := w) (R := 1) (by norm_num) hd.diffContOnCl h
  rwa [(upper17_dens t w).deriv,div_one] at hh

theorem upper17_taylor (t : ℝ) {z w : ℂ} (hw : ‖w-z‖ ≤ 1) :
    ‖gauss15Φ (t+w)-gauss15Φ (t+z)-(w-z)*gauss15φ (t+z)‖ ≤
      upper17Cap z * ‖w-z‖ * ‖w-z‖ := by
  let D := closedBall z ‖w-z‖
  have hD : Convex ℝ D := convex_closedBall _ _
  have hz : z ∈ D := mem_closedBall_self (norm_nonneg _)
  have hw' : w ∈ D := mem_closedBall.mpr (by rw [dist_eq_norm])
  have hs (x : ℂ) (hx : x ∈ D) : ‖gauss15φ (t+x)-gauss15φ (t+z)‖ ≤
      upper17Cap z * ‖w-z‖ := by
    have h := hD.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f' := fun y => -(t+y)*gauss15φ (t+y))
      (fun y _ => (upper17_dens t y).hasDerivWithinAt)
      (fun _ hy => upper17_cauchy t ((mem_closedBall.mp hy).trans hw)) hz hx
    exact h.trans (mul_le_mul_of_nonneg_left (by rw [←dist_eq_norm]; exact mem_closedBall.mp hx)
      (upper17_cap_pos _).le)
  let F := fun x : ℂ => gauss15Φ (t+x)-x*gauss15φ (t+z)
  have hf (x : ℂ) : HasDerivAt F (gauss15φ (t+x)-gauss15φ (t+z)) x := by
    simpa only [F,Function.comp_def,mul_one,one_mul] using
      ((gauss15_cdf (t+x)).comp x ((hasDerivAt_id' x).const_add (t:ℂ))).sub
        ((hasDerivAt_id' x).mul_const (gauss15φ (t+z)))
  have h := hD.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun x => gauss15φ (t+x)-gauss15φ (t+z))
    (fun x _ => (hf x).hasDerivWithinAt) hs hz hw'
  refine le_trans (le_of_eq ?_) h
  congr 1
  unfold F
  ring

end Selection