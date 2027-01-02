import Run18RootRowsLift
import Run18RootFlipLeft
import Run18RootArcResult

/-! Infinitude passes to the row with the first two multiplicities exchanged. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem rootrows18_left (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (hi : rootrows18Many k l m α h) : rootrows18Many l k m α h := by
  have he := rootarc18_result ha hl hi 0 ⟨le_rfl,zero_le_one⟩
  obtain ⟨a,ha',hs⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
    (he.filter_mono nhdsWithin_le_nhds)
  apply rootrows18_interval (g:=fun u => -u/(1-u)) ha'
  · intro x hx y hy hg
    have h1 : 0 < 1-x := sub_pos.mpr (hx.2.trans zero_lt_one)
    have h2 : 0 < 1-y := sub_pos.mpr (hy.2.trans zero_lt_one)
    have := (div_eq_div_iff h1.ne' h2.ne').mp hg
    linarith only [this]
  intro u hu
  obtain ⟨d,hd⟩ := hs ⟨hu.1.le,hu.2⟩
  have hv : 0 < 1-u := sub_pos.mpr (hu.2.trans zero_lt_one)
  exact rootrows18_lift ha hl hk hm
    ⟨div_pos (neg_pos.mpr hu.2) hv,(div_lt_one hv).mpr (by linarith)⟩
    (rootflip18_left hu.2 hd)

end Selection
