import Run18BridgeRoster
import Run18OrdersPhase

/-! Every optimal probability law for Gaussian selection is attained by
an independent model, including at the critical order. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} [NeZero n] {D a h : ℝ}

theorem orders18_selection (hd : 0 < D) (ha : 1 < a) (hh : h ∈ Icc 0 (log n)) :
    IsGreatest (bridge18Values D {p : Fin n → ℝ | Law p ∧ entropy a p = h})
      (bridge18Scale D * orbit11Answer true n a h) ∧
    bridge18Winners n D a h = {p | Orbit11Opt true a h p} :=
  ⟨(bridge18_renyi hd ha hh).1,bridge18_winners hd ha hh⟩

theorem orders18_selection_phase (hn : 2 < n) (hd : 0 < D) (ha : 1 < a) :
    (∀ h ∈ Ioo 0 (log n), ∃ p ∈ bridge18Winners n D a h, TwoPattern p 1 (n-1)) ↔
      ray18Tau n ≤ a := by
  rw [← (ray18_phase hn).2.2.2.1 a ha]
  unfold Ray18All
  apply forall_congr'
  intro h
  apply forall_congr'
  intro hh
  simp only [bridge18_winners hd ha (Ioo_subset_Icc_self hh),Set.mem_setOf_eq]

theorem orders18_selection_count (hn : 2 < n) (hd : 0 < D) (ht : ray18Tau n < a)
    (hh : h ∈ Ioo 0 (log n)) :
    bridge18Winners n D a h = range (full18Law n a h) ∧
    (bridge18Winners n D a h).ncard = n := by
  obtain ⟨_,_,he,hc,_⟩ := ray18_exact ht hh
  rw [bridge18_winners hd ((ray18_phase hn).1.trans ht) (Ioo_subset_Icc_self hh)]
  exact ⟨he,hc⟩

end Selection
