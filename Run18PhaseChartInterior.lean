import Run18PhaseChartLocal

/-! Every interior angle has an analytic neighborhood, including angles off the stationary set. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem phasechart18_interior (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    AnalyticOnNhd ℝ (phasechart18F k l m α h) (Ioo 0 1) := by
  intro t ht
  have H : Orbit11Shape k l m t := ⟨hk,hm,ht.1,ht.2⟩
  obtain ⟨d,hd,_⟩ := H.scale_unique ha lo hi
  obtain ⟨G,hG,_,he⟩ := phasechart18_local ha hk hl hm lo hi ⟨ht.1.le,ht.2.le⟩ hd
  apply hG.congr
  filter_upwards [he,Ioo_mem_nhds ht.1 ht.2] with x he' hx
  exact (he' hx).symm

theorem phasechart18_set (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    rootdepth18Set (phasechart18F k l m α h) 0 1 =
      {u : ℝ | Orbit11Root k l m α h u} := by
  rw [← rootdirect18_set ha hk hl hm lo hi]
  ext t
  apply and_congr_right
  intro ht
  have hn : t*(1-t) ≠ 0 := mul_ne_zero ht.1.ne' (sub_pos.mpr ht.2).ne'
  rw [phasechart18F,mul_eq_zero,or_iff_right hn]

end Selection
