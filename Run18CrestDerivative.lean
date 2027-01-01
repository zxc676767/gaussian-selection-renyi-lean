import Run18CrestJoint
import Run18FloorDerivative

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

def crest18H (d u : ℝ) := (√d+√u)/floor18A (d+u)

variable {a b d e u v : ℝ}

theorem crest18_sign (d u : ℝ) :
    crest18I d u * exp (-(d+u)/2) = 1-(1+u+√d*√u)*exp (-(d+u)/2) := by
  rw [crest18I,sub_mul,←exp_add,show (d+u)/2 + -(d+u)/2 = 0 by ring,exp_zero]

theorem crest18_d (hd : 0 ≤ d) (hu : 0 < u) :
    HasDerivAt (crest18H d)
      (crest18I d u * exp (-(d+u)/2)/(2*√u*(floor18A (d+u))^2)) u := by
  have hx := add_pos_of_nonneg_of_pos hd hu
  have ha := floor18_a_pos hx
  have hs := sqrt_pos.mpr hu
  have ht : HasDerivAt (fun x => floor18A (d+x)) (exp (-(d+u)/2)/2) u := by
    simpa only [mul_one,Function.comp_def] using
      (floor18_a_d (d+u)).comp u ((hasDerivAt_id' u).const_add d)
  convert ((Real.hasDerivAt_sqrt hu.ne').const_add (√d)).div ht ha.ne' using 1
  rw [crest18_sign,div_mul_eq_div_div]
  congr 1
  field_simp
  unfold floor18A
  rw [show -(d+u) = -u + -d by ring]
  linarith only [congrArg (fun w => (w * √u)*exp ((-u + -d)/2)) (sq_sqrt hu.le)]

theorem crest18_f (hu : 0 ≤ u) (hv : u ≤ d) :
    race18G d u = √2*floor18F (d+u) := by
  rw [race18G,race18_left hu hv,sqrt_mul (by norm_num),floor18F,mul_div_assoc]

theorem crest18_h (hu : d ≤ u) : race18G d u = crest18H d u := by
  rw [race18G,race18_right hu,crest18H]

end Selection
