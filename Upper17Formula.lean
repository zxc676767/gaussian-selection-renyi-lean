import Upper17Eval
import Upper17Mix
import Upper17Model

noncomputable section
open MeasureTheory ProbabilityTheory
namespace Selection

def upper17Moment (k l m r : ℕ) (u d w : ℝ) :=
  ∫ t, orbit11D k l m u d t * gaussianOmega (t-w) * (t-w)^r

variable {k l m : ℕ}

theorem upper17_formulaA (h : 0 < k) (l m r : ℕ) (u d : ℝ) :
    upper17Moment k l m r u d 0 =
      upper17Eval (pg9_normal r) (upper17Mix (k-1) l m 0 (u*d) d) := by
  rw [upper17Moment,upper17_eval]
  apply integral_congr_ae
  filter_upwards with t
  rw [upper17_mix_apply,orbit11D,gaussianOmega]
  simp only [sub_zero,add_zero]
  rw [show gaussianPhi t^k = gaussianPhi t^(k-1)*gaussianPhi t by
    rw [←pow_succ,Nat.sub_add_cancel h]]
  have hp := (gaussianPhi_pos t).ne'
  field_simp
  ring

theorem upper17_formulaB (h : 0 < l) (k m r : ℕ) (u d : ℝ) :
    upper17Moment k l m r u d (-(u*d)) =
      upper17Eval (pg9_normal r) (upper17Mix k (l-1) m (-(u*d)) 0 (d-u*d)) := by
  rw [upper17Moment,upper17_eval]
  conv_lhs => rw [←integral_add_right_eq_self _ (-(u*d))]
  apply integral_congr_ae
  filter_upwards with t
  rw [upper17_mix_apply,orbit11D,gaussianOmega]
  simp only [add_sub_cancel_right,neg_add_cancel_right,add_neg_cancel_right,add_zero,show t+ -(u*d)+d=t+(d-u*d) by ring]
  rw [show gaussianPhi t^l = gaussianPhi t^(l-1)*gaussianPhi t by
    rw [←pow_succ,Nat.sub_add_cancel h]]
  have hp := (gaussianPhi_pos t).ne'
  field_simp
  ring

theorem upper17_formulaC (h : 0 < m) (k l r : ℕ) (u d : ℝ) :
    upper17Moment k l m r u d (-d) =
      upper17Eval (pg9_normal r) (upper17Mix k l (m-1) (-d) (u*d-d) 0) := by
  rw [upper17Moment,upper17_eval]
  conv_lhs => rw [←integral_add_right_eq_self _ (-d)]
  apply integral_congr_ae
  filter_upwards with t
  rw [upper17_mix_apply,orbit11D,gaussianOmega]
  simp only [add_sub_cancel_right,neg_add_cancel_right,add_neg_cancel_right,add_zero,show t+ -d+u*d=t+(u*d-d) by ring]
  rw [show gaussianPhi t^m = gaussianPhi t^(m-1)*gaussianPhi t by
    rw [←pow_succ,Nat.sub_add_cancel h]]
  have hp := (gaussianPhi_pos t).ne'
  field_simp
  ring

end Selection