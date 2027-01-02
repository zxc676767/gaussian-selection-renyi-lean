import Run18ContinuityWindow
import Tail18Final

/-! No missing low-order case at the top entropy band. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} [NeZero n] {h : ℝ}

theorem continuity18_min (hn : 1 < n) (hh : h ∈ Ioo 0 (log n)) :
    ∀ᶠ a : ℝ in 𝓝[>] 1, {p : Fin n → ℝ | Orbit11Opt false a h p} =
      range (full18Law n a h) ∧ {p : Fin n → ℝ | Orbit11Opt false a h p}.ncard = n := by
  obtain ⟨b,hb,ht⟩ := full18_explicit hn hh.1
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)] with a ha ha'
  exact (ht a ⟨ha,ha'⟩ h ⟨le_rfl,hh.2⟩).2.2.2

theorem continuity18_high (hn : 1 < n) (hh : h ∈ Ioo (log (n-1:ℕ)) (log n)) :
    ∀ᶠ a : ℝ in 𝓝[>] 1,
      {p : Fin n → ℝ | Orbit11Opt true a h p} = range (tail18Law n a h) ∧
      {p : Fin n → ℝ | Orbit11Opt false a h p} = range (full18Law n a h) ∧
      {p : Fin n → ℝ | Orbit11Opt true a h p}.ncard = n ∧
      {p : Fin n → ℝ | Orbit11Opt false a h p}.ncard = n := by
  filter_upwards [continuity18_window n hh.1] with a ha
  obtain ⟨hc,_,hd⟩ := tail18_scale hn (sub_pos.mpr ha.1) ha.2.1
  have hl := ((tail18_effective ha.1 (by omega : 0 < n-1)
    (by omega : n-1 < n) ha.2.1).1.trans_le ha.2.2).le
  rw [show n-(n-1)=1 by omega] at hl
  have ht : Tail18Last n a h (tail18D n (a-1)) := ⟨hn,ha.1,hc,hd,hl,hh.2⟩
  exact ht.both

end Selection
