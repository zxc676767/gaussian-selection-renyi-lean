import Cut18Rank
import List12Raw

/-! Stability of each support-reversal test beyond a single dimension,
including weak comparisons and isolated ties. -/
noncomputable section
open Real Set
namespace Selection

variable {n d k : ℕ} [NeZero n] [NeZero d] {a α w : ℝ}

theorem jump18_compare (strict : Bool) (ha : 1 < a) (hh : a ≤ α)
    (hc : cut18Dim a ≤ d) (hd : d ≤ n) (hk : 0 < k) (hkd : k ≤ d)
    (hw : w ∈ Icc 0 (orbit11UniformWidth k)) :
    (Orbit12Rel strict α (orbit12Cut n k w) ↔ Orbit12Rel strict α (orbit12Cut d k w)) ∧
    (Orbit12Rel strict (orbit12Cut n k w) α ↔ Orbit12Rel strict (orbit12Cut d k w) α) := by
  have hw' := orbit12_width_bound hk hkd hw
  rw [orbit12_top_uniform] at hw'
  have ht := (cut18_tail (NeZero.pos d) hd hw' ha hc).trans_le hh
  rw [orbit12_update hk hkd hd hw]
  cases strict
  · change (α ≤ max _ _ ↔ α ≤ _) ∧ (max _ _ ≤ α ↔ _ ≤ α)
    rw [le_max_iff,max_le_iff]
    exact ⟨or_iff_left ht.not_le,and_iff_left ht.le⟩
  change (α < max _ _ ↔ α < _) ∧ (max _ _ < α ↔ _ < α)
  rw [lt_max_iff,max_lt_iff]
  exact ⟨or_iff_left (not_lt_of_ge ht.le),and_iff_left ht⟩

theorem jump18_band [NeZero k] (strict : Bool) (ha : 1 < a) (hh : a ≤ α)
    (hc : cut18Dim a ≤ d) (hd : d ≤ n) (hk : k < n) :
    0 < orbit12Band strict (orbit12Diagram n k) (orbit11UniformWidth k) α ↔
      k < d ∧ 0 < orbit12Band strict (orbit12Diagram d k) (orbit11UniformWidth k) α := by
  have hpos := NeZero.pos k
  constructor
  · intro h
    obtain ⟨u,v,hu,huv,hv,h1,h2⟩ := (orbit12_diagram_band strict α hk.le).mp h
    have hwu : u ∈ Icc 0 (orbit11UniformWidth k) := ⟨hu,huv.le.trans hv⟩
    have hα : α ≤ orbit12Cut n k u := by
      cases strict
      · exact h1
      exact (show α < orbit12Cut n k u from h1).le
    have hkd := (cut18_reduce hpos hk.le hd hwu ha hc (hh.trans hα)).1
    refine ⟨hkd,(orbit12_diagram_band strict α hkd.le).mpr ⟨u,v,hu,huv,hv,?_,?_⟩⟩
    · exact (jump18_compare strict ha hh hc hd hpos hkd.le hwu).1.mp h1
    exact (jump18_compare strict ha hh hc hd hpos hkd.le ⟨hu.trans huv.le,hv⟩).2.mp h2
  rintro ⟨hkd,h⟩
  obtain ⟨u,v,hu,huv,hv,h1,h2⟩ := (orbit12_diagram_band strict α hkd.le).mp h
  refine (orbit12_diagram_band strict α hk.le).mpr ⟨u,v,hu,huv,hv,?_,?_⟩
  · exact (jump18_compare strict ha hh hc hd hpos hkd.le ⟨hu,huv.le.trans hv⟩).1.mpr h1
  exact (jump18_compare strict ha hh hc hd hpos hkd.le ⟨hu.trans huv.le,hv⟩).2.mpr h2

end Selection

