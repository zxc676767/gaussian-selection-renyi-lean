import Run18EnvelopeTail
import Run18AtlasStable

/-! Generalized inverse of the least stabilizing dimension.
Equality is on the exceptional side. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {d j : ℕ} {b a : ℝ}

theorem envelope18_lower (hd : 2 ≤ d) :
    0 < envelope18Tail d := by
  obtain ⟨_,_,_,h⟩ := envelope18_max hd
  exact (envelope18_positive hd).trans_le (h d le_rfl)

theorem envelope18_inverse (hd : 2 ≤ d) (hb : 0 < b) :
    d < atlas18Base b ↔ b ≤ envelope18Tail d := by
  obtain ⟨j,hj,hm,h⟩ := envelope18_max hd
  constructor
  · intro hc
    let k := atlas18Base b - 1
    have hk : d ≤ k := by unfold k;omega
    have he : k+1 = atlas18Base b := by unfold k;omega
    have hx : k+1 ∈ atlas18Set b := by rw [he];exact (atlas18_greatest hb).1
    exact ((envelope18_iff hb (hd.trans hk)).mp hx).trans (h k hk)
  intro hl
  have ht := (Finset.mem_Ico.mp hj).1
  exact ht.trans_lt (envelope18_bound hb (hd.trans ht) (hl.trans_eq hm))

theorem envelope18_stable [NeZero d] (hd : 2 ≤ d) (hb : 0 < b) :
    Atlas18Stable d b ↔ envelope18Tail d < b := by
  rw [atlas18_stable hb,←not_lt,envelope18_inverse hd hb,not_le]

theorem envelope18_decreasing (hd : 2 ≤ d) (hj : d ≤ j) :
    envelope18Tail j ≤ envelope18Tail d := by
  obtain ⟨_,_,_,h⟩ := envelope18_max hd
  obtain ⟨k,hk,he,_⟩ := envelope18_max (hd.trans hj)
  exact he.trans_le (h k (hj.trans (Finset.mem_Ico.mp hk).1))

end Selection
