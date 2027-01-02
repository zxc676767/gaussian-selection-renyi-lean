import Run18PhaseWidthLocal

/-! Analyticity of the exact objective throughout the open arc. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem phasewidth18_interior (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    AnalyticOnNhd ℝ (orbit11Track k l m α h) (Ioo 0 1) := by
  letI : NeZero (k+l+m) := ⟨by omega⟩
  let B : Orbit11Block (k+l+m) k l m := Orbit11Block.canon (le_refl (k+l+m))
  intro t ht
  have H : Orbit11Shape k l m t := ⟨hk,hm,ht.1,ht.2⟩
  obtain ⟨d,hd,_⟩ := H.scale_unique ha lo hi
  obtain ⟨G,hG,_,he⟩ := phasewidth18_local B ha hk hl hm lo hi ⟨ht.1.le,ht.2.le⟩ hd
  apply hG.congr
  filter_upwards [he,Ioo_mem_nhds ht.1 ht.2] with x he' hx
  exact (he' hx).symm

end Selection
