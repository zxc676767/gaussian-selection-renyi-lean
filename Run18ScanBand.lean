import Run18ScanAbove
import Run18ScanBelow

/-! An asymptotic band for the actual critical order.
The two leading constants are different. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


theorem scan18_increment :
    Tendsto (fun j : ℕ => ray18Tau (j+3)-1) atTop (𝓝 0) := by
  simpa only [sub_self] using (ray18_limit.sub_const 1)

theorem scan18_slope :
    Tendsto (fun j : ℕ => (2/√π)*scan18R (ray18Tau (j+3)-1))
      atTop (𝓝 (2/√π)) := by
  have hs := ((scan18_r.tendsto 0).comp scan18_increment).const_mul (2/√π)
  have h₀ : scan18R 0 = 1 := by simp [scan18R]
  rwa [h₀,mul_one] at hs

theorem scan18_second {C : ℝ} (hc : 2/√π < C) :
    ∀ᶠ j : ℕ in atTop,
      barrier18K (j+3)*(ray18Tau (j+3)-1) < √π/2+C*(ray18Tau (j+3)-1) := by
  filter_upwards [eventually_gt_atTop 0,scan18_slope.eventually (gt_mem_nhds hc)]
    with j hj hs
  have hp := sub_pos.mpr (ray18_positive (by omega : 2 < j+3))
  refine (scan18_upper (by omega : 4 ≤ j+3)).trans_lt ?_
  rw [mul_assoc,mul_comm C]
  exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left hs hp)

theorem scan18_band {L U : ℝ} (hl : L < bin18Lambda) (hu : √π/2 < U) :
    ∀ᶠ j : ℕ in atTop,
      barrier18K (j+3)*(ray18Tau (j+3)-1) ∈ Ioo L U := by
  have hR := (scan18_increment.mul scan18_slope).const_add (√π/2)
  rw [zero_mul,add_zero] at hR
  filter_upwards [eventually_gt_atTop 0,scan18_below hl,hR.eventually (gt_mem_nhds hu)]
    with j hj h₁ h₂
  refine ⟨h₁,(scan18_upper (by omega : 4 ≤ j+3)).trans_lt ?_⟩
  rw [mul_assoc]
  exact h₂

end Selection
