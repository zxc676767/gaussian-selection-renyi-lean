import Run18RootRowsLift
import Run18RootFlipRight
import Run18RootArcResult

/-! Infinitude passes to the row with the last two multiplicities exchanged. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem rootrows18_right (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (hi : rootrows18Many k l m α h) : rootrows18Many k m l α h := by
  have he := rootarc18_result ha hl hi 1 ⟨zero_le_one,le_rfl⟩
  obtain ⟨a,ha',hs⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (he.filter_mono nhdsWithin_le_nhds)
  apply rootrows18_interval (g:=fun u => 1/u) ha'
  · intro x hx y hy hg
    have h1 := zero_lt_one.trans hx.1
    have h2 := zero_lt_one.trans hy.1
    have := (div_eq_div_iff h1.ne' h2.ne').mp hg
    linarith only [this]
  intro u hu
  obtain ⟨d,hd⟩ := hs ⟨hu.1,hu.2.le⟩
  have hv := zero_lt_one.trans hu.1
  exact rootrows18_lift ha hk hm hl ⟨one_div_pos.mpr hv,(div_lt_one hv).mpr hu.1⟩
    (rootflip18_right hu.1 hd)

end Selection
