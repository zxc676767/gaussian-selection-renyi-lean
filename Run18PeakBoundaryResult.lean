import Run18PeakBoundaryLeft

/-! Every complete equal-tail law on the threshold fiber is maximizing. This theorem does not exclude split co-winners. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {c : ℕ}

theorem peakbd18_all (hc : 1 ≤ c) (hu : 0 < u) (hs : PeakCut18Shape c u s)
    {q : Fin (c+1+1) → ℝ} (hq : Law q) (he : entropy (1+u) q = s)
    (ht : TwoPattern q 1 (c+1)) : Orbit11Opt true (1+u) s q := by
  have ha := lt_add_of_pos_right (1:ℝ) hu
  have hh : s ∈ Ioc 0 (log 2) := ⟨hs.interior.1,hs.interior.2.le⟩
  have hv := tailbr18_value (Nat.succ_pos c) le_rfl ha hs.interior hq he ht
  obtain ⟨p,ho⟩ := orbit12_achieved true ha (Ioo_subset_Icc_self (ordmax18_domain hc hh))
  have hm : IsMaxOn gaussianWidth {r | Law r ∧ entropy (1+u) r = s} p := ho.2.2
  have hle : gaussianWidth p ≤ gaussianWidth q := by
    rw [hv]
    rcases ordmax18_options hc ha hh ho with h|h
    · exact (tailbr18_value (Nat.succ_pos c) le_rfl ha hs.interior ho.1 ho.2.1 h).le
    obtain ⟨t,ht',hw⟩ := peakbd18_split hc ha ho.1 ho.2.1 h
    exact hw.trans_le (peakbd18_left hc hu hs ht')
  exact ⟨hq,he,isMaxOn_iff.mpr fun r hr => (isMaxOn_iff.mp hm r hr).trans hle⟩

theorem peakbd18_result (hc : 1 ≤ c) (hu : 0 < u) (hs : PeakCut18Shape c u s) :
    peakpin18Flat c u s := by
  obtain ⟨hp,he,ht,_⟩ := tailbr18_feasible (Nat.succ_pos c) le_rfl
    (lt_add_of_pos_right _ hu) hs.interior
  exact ⟨_,peakbd18_all hc hu hs hp he ht,ht⟩

end Selection
