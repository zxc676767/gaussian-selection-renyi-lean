import Run18CrestJoint
import Run18RarePivot

/-! A global lower bound in the depth variable at the critical width. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

theorem crest18_exp :
    exp ((rare18D+dagger18Z)/2) = 1+dagger18Z+rare18A*rare18S := by
  have h := dagger18_point
  rw [rare18_d.2.1,show (dagger18Z*dagger18D^2+dagger18Z)/2 =
      dagger18Z*(1+dagger18D^2)/2 by ring,h.zero,exp_log
      (by have h₁ := h.lower; have h₂ := floor18_z_pos.trans h.bounds.1; positivity),rare18A]
  linarith only [congrArg (fun w => w*(1+dagger18D)) rare18_s.2,rare18_s.2]

theorem crest18_slope :
    exp ((rare18D+dagger18Z)/2)*rare18A = rare18S := by
  have he := rare18_contact.1
  rw [neg_div,exp_neg] at he
  rw [rare18A,←he,mul_left_comm,mul_inv_cancel₀ (exp_pos _).ne',mul_one]

theorem crest18_contact : crest18I rare18D dagger18Z = 0 := by
  rw [crest18I,crest18_exp,show √rare18D = rare18A from sqrt_sq rare18_a.1.le]
  exact sub_self _

theorem crest18_cap {d : ℝ} (hd : 0 ≤ d) :
    (√d-rare18A)^2 * exp ((rare18D+dagger18Z)/2)/2 ≤ crest18I d dagger18Z := by
  let t := (rare18D+dagger18Z)/2
  have h : exp t*(1+(d-rare18D)/2) ≤ exp ((d+dagger18Z)/2) := by
    rw [show (d+dagger18Z)/2 = t+(d-rare18D)/2 by unfold t;ring,exp_add,add_comm 1]
    exact mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos t).le
  change _ ≤ exp ((d+dagger18Z)/2) - (1+dagger18Z+√d*rare18S)
  have he : exp t = 1+dagger18Z+rare18A*rare18S := crest18_exp
  have hh : exp t*rare18A = rare18S := crest18_slope
  change (√d-rare18A)^2 * exp t/2 ≤ _
  have ha : rare18D = rare18A^2 := rfl
  linarith only [he,h,congrArg (fun w => exp t*w) (sq_sqrt hd),
    congrArg (fun w => exp t*w) ha,congrArg (fun w => rare18A*w) hh,
    congrArg (fun w => √d*w) hh]

end Selection
