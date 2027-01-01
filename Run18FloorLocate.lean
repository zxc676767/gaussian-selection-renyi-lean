import Run18FloorDerivative

/-! Stability of an approximate constrained minimum, including the cases
where a moving left or right boundary meets the stationary point. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

theorem floor18_locate {ι : Type*} {l : Filter ι} {u v d : ι → ℝ} {z : ℝ}
    (hz : 0 < z) (hv : Tendsto v l (𝓝 z)) (hd : Tendsto d l (𝓝 0))
    (ha : ∀ᶠ i in l, 0 < u i ∧ min (u i) floor18Z ≤ v i ∧
      v i ≤ max (u i + d i) floor18Z)
    (hf : ∀ y > floor18F z, ∀ᶠ i in l, floor18F (u i) < y) :
    Tendsto u l (𝓝 z) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro x hx
    rcases le_or_gt x 0 with ht|ht
    · filter_upwards [ha] with i hi using ht.trans_lt hi.1
    rcases le_or_gt z floor18Z with h|h
    · have hy := floor18_f_left (show x ∈ Ioc 0 floor18Z from ⟨ht,hx.le.trans h⟩)
        ⟨hz,h⟩ hx
      filter_upwards [ha,hf _ hy] with i hi hi'
      by_contra! hu
      exact hi'.not_le (floor18_f_left.antitoneOn ⟨hi.1,(hu.trans hx.le).trans h⟩
        ⟨ht,hx.le.trans h⟩ hu)
    have hs := hv.sub hd
    rw [sub_zero] at hs
    filter_upwards [ha,(tendsto_order.mp hv).1 _ h,(tendsto_order.mp hs).1 _ hx]
      with i hi hi' hx'
    have hle : v i ≤ u i + d i := (le_max_iff.mp hi.2.2).resolve_right hi'.not_le
    exact hx'.trans_le (sub_le_iff_le_add.mpr hle)
  intro x hx
  rcases le_or_gt floor18Z z with h|h
  · have hy := floor18_f_right (show z ∈ Ici floor18Z from h) (h.trans hx.le) hx
    filter_upwards [hf _ hy] with i hi'
    by_contra! hu
    exact hi'.not_le (floor18_f_right.monotoneOn (h.trans hx.le)
      ((h.trans hx.le).trans hu) hu)
  filter_upwards [ha,(tendsto_order.mp hv).2 _ h,(tendsto_order.mp hv).2 _ hx] with i hi hi' hx'
  have hle : u i ≤ v i := (min_le_iff.mp hi.2.1).resolve_right hi'.not_le
  exact hle.trans_lt hx'

end Selection
