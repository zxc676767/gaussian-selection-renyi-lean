import Run18EnvelopeInverse
import Run18AtlasLimit

/-! A level just above the maximum admits no exceptional support
larger than d. This handles plateaus and ties without interpolating
the integer-valued inverse. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


def envelope18Above (d : ℕ) := envelope18Tail d * (1 + envelope18Tail d)

theorem envelope18_small : Tendsto envelope18Tail atTop (𝓝[>] (0:ℝ)) := by
  have hp : ∀ᶠ d : ℕ in atTop, 0 < envelope18Tail d := by
    filter_upwards [eventually_ge_atTop 2] with d hd using envelope18_lower hd
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨?_,?_⟩,hp⟩
  · intro t ht
    exact hp.mono fun _ h => ht.trans h
  intro t ht
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop (atlas18Base t)] with d hd hh
  exact lt_of_not_ge fun h => (not_lt.mpr hh) ((envelope18_inverse hd ht).mpr h)

theorem envelope18_above {d : ℕ} (hd : 2 ≤ d) :
    envelope18Tail d < envelope18Above d := by
  have hp := envelope18_lower hd
  exact lt_mul_of_one_lt_right hp (lt_add_of_pos_right 1 hp)

theorem envelope18_above_limit : Tendsto envelope18Above atTop (𝓝[>] (0:ℝ)) := by
  have h := tendsto_nhdsWithin_iff.mp envelope18_small
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have ht := h.1.mul (h.1.const_add 1)
    rw [zero_mul] at ht
    exact ht
  filter_upwards [eventually_ge_atTop 2] with d hd
  exact (envelope18_lower hd).trans (envelope18_above hd)

end Selection
