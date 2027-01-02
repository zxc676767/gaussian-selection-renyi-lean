import Run18PhaseChartLocal
import Run18PhaseChartEnds

/-! Represent the true residual by an analytic germ at the right merger and, in the finite-scale regime, at the left merger. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

theorem phasechart18_end (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    ∃ R : ℝ → ℝ, AnalyticAt ℝ R 1 ∧ R 1 = 0 ∧
      phasechart18F k l m α h =ᶠ[𝓝[<] 1] R := by
  obtain ⟨d,hd⟩ := phasechart18_right ha hk hm lo hi
  obtain ⟨G,hG,hv,he⟩ := phasechart18_local ha hk hl hm lo hi
    ⟨zero_le_one,le_rfl⟩ hd
  refine ⟨G,hG,by simp [hv],?_⟩
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,Ioo_mem_nhdsLT zero_lt_one] with t ht ht'
  exact ht ht'

theorem phasechart18_start (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    ∃ L : ℝ → ℝ, L 0 = 0 ∧ (log ↑(k+l : ℕ) < h →
      AnalyticAt ℝ L 0 ∧ phasechart18F k l m α h =ᶠ[𝓝[>] 0] L) := by
  by_cases hh : log ↑(k+l : ℕ) < h
  · obtain ⟨d,hd⟩ := phasechart18_left ha hk hm hh hi
    obtain ⟨G,hG,hv,he⟩ := phasechart18_local ha hk hl hm lo hi
      ⟨le_rfl,zero_le_one⟩ hd
    refine ⟨G,by simp [hv],fun _ => ⟨hG,?_⟩⟩
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,Ioo_mem_nhdsGT zero_lt_one] with t ht ht'
    exact ht ht'
  exact ⟨fun _ => 0,rfl,fun h => (hh h).elim⟩

end Selection
