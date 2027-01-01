import Run18EnvelopeSmall

/-! Sharp asymptotics of the worst adjacent peak over all subsequent
dimensions. This is an envelope theorem and does not assume that the
individual peaks are monotone. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


theorem envelope18_limit :
    Tendsto (fun d : ℕ => 2 * envelope18Tail d * log d) atTop (𝓝 dagger18Z) := by
  have hs := (tendsto_nhdsWithin_iff.mp envelope18_small).1
  have hc := hs.const_add 1
  rw [add_zero] at hc
  have hl := (atlas18_limit.comp envelope18_above_limit).div hc one_ne_zero
  rw [div_one] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl
    (atlas18_limit.comp envelope18_small) ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with d hd
    have hp := envelope18_lower hd
    have hh := envelope18_above hd
    have hu := hp.trans hh
    have he := (atlas18_bounds hu).1
    have hk : atlas18Base (envelope18Above d) ≤ d :=
      le_of_not_gt fun h => hh.not_le ((envelope18_inverse hd hu).mp h)
    have hlog := log_le_log (Nat.cast_pos.mpr he) (Nat.cast_le.mpr hk)
    change 2 * envelope18Above d * log (atlas18Base (envelope18Above d)) /
      (1+envelope18Tail d) ≤ 2 * envelope18Tail d * log d
    rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ 2 * envelope18Above d * log d :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = _ := by unfold envelope18Above;ring
  filter_upwards [eventually_ge_atTop 2] with d hd
  have hp := envelope18_lower hd
  have he := (envelope18_inverse hd hp).mpr le_rfl
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr (by omega)
  exact mul_le_mul_of_nonneg_left (log_le_log hd' (Nat.cast_le.mpr he.le)) (by positivity)

end Selection
