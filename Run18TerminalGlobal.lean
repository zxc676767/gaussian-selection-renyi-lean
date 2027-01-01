import Run18TerminalLimit
import Run18TerminalObstruction

/-! The sentinel can be removed. The largest interval for both
single-level comparisons is obtained as a limit of problems with
explicit finite dimension cutoffs. The threshold may be zero here. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


def terminal18Range : Set ℝ :=
  {t | 0 ≤ t ∧ ∀ a ∈ Ioo 0 t, ∀ n ≥ 2, Terminal18Good n a}

def terminal18B := terminal18Star (triadOrder-1)

theorem terminal18_upper :
    ∃ b ∈ Ioo (0:ℝ) (triadOrder-1), Cut18Bounds (1+b) ∧
      ∀ t ∈ terminal18Range, t ≤ b := by
  obtain ⟨b,hb,hc,h⟩ := terminal18_witness
  refine ⟨b,hb,hc,fun t ht => le_of_not_gt fun hbt => ?_⟩
  exact h b le_rfl _ le_rfl (ht.2 b ⟨hb.1,hbt⟩ _
    ((by norm_num : 2 ≤ 3).trans (terminal18_cap b)))

theorem terminal18_global :
    IsGreatest terminal18Range terminal18B ∧ terminal18B < triadOrder-1 := by
  obtain ⟨b,hb,_,h⟩ := terminal18_upper
  have hm := terminal18_greatest (hb.1.le.trans hb.2.le)
  have he : terminal18B ∈ terminal18Range := ⟨hm.1.1,hm.1.2.2⟩
  exact ⟨⟨he,fun t ht => hm.2 ⟨ht.1,(h t ht).trans hb.2.le,ht.2⟩⟩,
    (h _ he).trans_lt hb.2⟩

theorem terminal18_reduction :
    Tendsto (terminal18Approx (triadOrder-1)) (𝓝[>] 0) (𝓝 terminal18B) ∧
      ∀ b ∈ Ioc 0 terminal18B, terminal18Approx (triadOrder-1) b = terminal18B := by
  have hc := terminal18_global.1.1.1.trans terminal18_global.2.le
  exact ⟨terminal18_limit hc,fun _ hb => terminal18_exact hc hb.1 hb.2⟩

end Selection
