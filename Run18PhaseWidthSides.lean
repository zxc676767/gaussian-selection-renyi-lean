import Run18PhaseWidthLocal

/-! Analytic boundary values coincide with the merged two-level vertex widths at each finite merger. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem phasewidth18_end [NeZero n] (B : Orbit11Block n k l m)
    (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    ∃ R : ℝ → ℝ, AnalyticAt ℝ R 1 ∧ R 1 = orbit11Track k 0 (l+m) α h (1/2) ∧
      orbit11Track k l m α h =ᶠ[𝓝[<] 1] R := by
  obtain ⟨d,hd⟩ := phasechart18_right ha hk hm lo hi
  obtain ⟨G,hG,hv,he⟩ := phasewidth18_local B ha hk hl hm lo hi
    ⟨zero_le_one,le_rfl⟩ hd
  refine ⟨G,hG,hv.trans (rootends18_right B ha hk hm hd).symm,?_⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,Ioo_mem_nhdsLT zero_lt_one] with t ht ht'
  exact ht ht'

theorem phasewidth18_start [NeZero n] (B : Orbit11Block n k l m)
    (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    ∃ L : ℝ → ℝ, (log ↑(k+l : ℕ) < h →
      AnalyticAt ℝ L 0 ∧ L 0 = orbit11Track (k+l) 0 m α h (1/2) ∧
       orbit11Track k l m α h =ᶠ[𝓝[>] 0] L) := by
  by_cases hh : log ↑(k+l : ℕ) < h
  · obtain ⟨d,hd⟩ := phasechart18_left ha hk hm hh hi
    obtain ⟨G,hG,hv,he⟩ := phasewidth18_local B ha hk hl hm lo hi
      ⟨le_rfl,zero_le_one⟩ hd
    refine ⟨G,fun _ => ⟨hG,hv.trans (rootends18_left B ha hk hm hd).symm,?_⟩⟩
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,Ioo_mem_nhdsGT zero_lt_one] with t ht ht'
    exact ht ht'
  exact ⟨fun _ => 0,fun h => (hh h).elim⟩

end Selection
