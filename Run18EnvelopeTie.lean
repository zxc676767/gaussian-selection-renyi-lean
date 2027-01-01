import Run18EnvelopePeak

/-! Exposure of the last label somewhere on the old entropy range
is equivalent to coexistence at a (possibly different) level. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {j : ℕ} {b : ℝ}

theorem envelope18_le (hb : 0 < b) (hj : 2 ≤ j)
    (he : j+1 ∈ atlas18Set b) : b ≤ envelope18Peak j := by
  have hp : 0 < j := by omega
  obtain ⟨h,hh,hw⟩ := (atlas18_test hp).mp he
  have ha : 1 < 1+b := by linarith only [hb]
  obtain ⟨p,ho,hs⟩ := (list12_win_iff ha).mp hw
  have ht : gaussianWidth p ∈ Icc 0 (orbit11UniformWidth j) :=
    ⟨orbit12_nonneg ho.1,cut18_width ha ho hp (Nat.le_succ j) hh.2⟩
  have hu : Orbit12Winner false (1+b) (gaussianWidth p) p :=
    (orbit12_dual ha).mpr ⟨rfl,by rw [ho.2.1];exact ho⟩
  have hk := (orbit12_cut_big hp (Nat.le_succ j) ht ha).mp
    ⟨p,hu,show j < (positiveSupport p).card by omega⟩
  obtain ⟨_,_,_,hm⟩ := envelope18_peak hj
  linarith only [hk,hm _ ht]

theorem envelope18_tie (hb : 0 < b) (hj : 2 ≤ j)
    (he : b ≤ envelope18Peak j) : Cut18Tie j (1+b) := by
  obtain ⟨w,hw,heq,_⟩ := envelope18_peak hj
  exact cut18_ties_below hj hw (by linarith only [hb])
    (by linarith only [he,heq])

theorem envelope18_mem (hj : 2 ≤ j) (ht : Cut18Tie j (1+b)) :
    j+1 ∈ atlas18Set b := by
  obtain ⟨h,hh,hw,_⟩ := ht
  exact (atlas18_test (show 1 ≤ j by omega)).mpr ⟨h,hh,hw⟩

theorem envelope18_iff (hb : 0 < b) (hj : 2 ≤ j) :
    j+1 ∈ atlas18Set b ↔ b ≤ envelope18Peak j :=
  ⟨envelope18_le hb hj,fun h => envelope18_mem hj (envelope18_tie hb hj h)⟩

theorem envelope18_coexist (hb : 0 < b) (hj : 2 ≤ j) :
    Cut18Tie j (1+b) ↔ b ≤ envelope18Peak j :=
  ⟨fun h => envelope18_le hb hj (envelope18_mem hj h),envelope18_tie hb hj⟩

end Selection
