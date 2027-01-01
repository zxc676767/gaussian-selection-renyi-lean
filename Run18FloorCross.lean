import Run18FloorPower
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The scalar stationary equation has exactly one positive root. -/
noncomputable section
open Real Set
namespace Selection

def floor18G (u : ℝ) := u/2-log (1+u)

theorem floor18_zero : floor18G 0 = 0 := by simp [floor18G]

theorem floor18_g_deriv {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt floor18G ((u-1)/(2*(1+u))) u := by
  have hv : 0 < 1+u := by linarith only [hu]
  convert ((hasDerivAt_id' u).div_const 2).sub
    (((hasDerivAt_id' u).const_add 1).log hv.ne') using 1
  field_simp
  ring

theorem floor18_left : StrictAntiOn floor18G (Icc 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · intro t ht
    exact (floor18_g_deriv ht.1).continuousAt.continuousWithinAt
  intro t ht
  rw [interior_Icc] at ht
  rw [(floor18_g_deriv ht.1.le).deriv]
  exact div_neg_of_neg_of_pos (sub_neg.mpr ht.2) (by have := ht.1; positivity)

theorem floor18_right : StrictMonoOn floor18G (Ici 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · intro t ht
    exact (floor18_g_deriv (zero_le_one.trans ht)).continuousAt.continuousWithinAt
  intro t ht
  rw [interior_Ici,mem_Ioi] at ht
  rw [(floor18_g_deriv (zero_lt_one.trans ht).le).deriv]
  exact div_pos (sub_pos.mpr ht) (by positivity)

theorem floor18_crossing :
    ∃ z ∈ Ioo (1:ℝ) 6, floor18G z = 0 := by
  have hl : floor18G 1 < 0 :=
    (floor18_left (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      zero_lt_one).trans_eq floor18_zero
  have hh : 0 < floor18G 6 := by
    unfold floor18G
    apply sub_pos.mpr
    rw [log_lt_iff_lt_exp (by norm_num),show (6:ℝ)/2 = 1+1+1 by norm_num,
      exp_add,exp_add]
    have h : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
    calc
      _ < (2:ℝ)*2*2 := by norm_num
      _ ≤ _ := by gcongr
  have hc : ContinuousOn floor18G (Icc 1 6) := fun x hx =>
    (floor18_g_deriv (zero_le_one.trans hx.1)).continuousAt.continuousWithinAt
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc (by norm_num : (1:ℝ) ≤ 6) hc
    (show (0:ℝ) ∈ Icc (floor18G 1) (floor18G 6) from ⟨hl.le,hh.le⟩)
  exact ⟨z,⟨lt_of_le_of_ne hz.1 (by rintro h;rw [←h] at he;exact hl.ne he),
    lt_of_le_of_ne hz.2 (by rintro h;rw [h] at he;exact hh.ne' he)⟩,he⟩

end Selection
