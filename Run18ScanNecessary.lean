import Run18RayLimit
import Run18PolySeries

/-! Read the explicit sufficient dimension test in the opposite
direction at the least valid order. Continuity avoids any assertion
about coexistence at that order. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} [NeZero n] {b : ℝ}

theorem scan18_before (hn : 4 ≤ n) (hb : 0 < b) (he : b < ray18Tau n-1) :
    log n ≤ poly18Main b + 4.5*b := by
  have hu : b ≤ 0.23 := by linarith only [he,ray18_four hn]
  have hc : 1 < 1+b := lt_add_of_pos_right 1 hb
  have ht : (n:ℝ) ≤ rankElementary (poly18Radius b) := by
    by_contra! hd
    have hd' : rankElementary (poly18Radius (1+b-1)) < n := by
      rwa [add_sub_cancel_left]
    have hr := poly18_joint_test hc (by linarith only [hu]) hd'
    apply (show 1+b < ray18Tau n by linarith only [he]).not_le
    apply (ray18_iff (by omega : 1 < n) hc).mp
    intro y hy
    obtain ⟨p,hp⟩ := orbit12_achieved (n := n) true hc (Ioo_subset_Icc_self hy)
    exact ⟨p,hp,value18_pattern (by omega) (hr y hy) p hp⟩
  have h := log_le_log (Nat.cast_pos.mpr (NeZero.pos n)) ht
  rw [poly18_expansion hb] at h
  exact h.trans (by linarith only [(poly18_error hb hu).2])

theorem scan18_necessary (hn : 4 ≤ n) :
    log n ≤ poly18Main (ray18Tau n-1) + 4.5*(ray18Tau n-1) := by
  have hp := sub_pos.mpr (ray18_positive (by omega : 2 < n))
  have he : ContinuousAt (fun b => poly18Main b + 4.5*b) (ray18Tau n-1) := by
    unfold poly18Main
    fun_prop (disch := positivity)
  apply ge_of_tendsto (he.continuousWithinAt (s := Iio (ray18Tau n-1)))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hp)] with x hx hx'
  exact scan18_before hn hx' hx

end Selection
