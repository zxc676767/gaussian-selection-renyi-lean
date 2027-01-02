import Run18PhaseTraceResult

/-! A one-sided endpoint limit gives a continuous representative on the closed initial interval. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F G W g : ℝ → ℝ} {a b x z : ℝ} {upper : Bool}
open MeasureTheory

def phasevar18Left (F : ℝ → ℝ) (z x : ℝ) := if x = 0 then z else F x

theorem phasevar18_germ (F : ℝ → ℝ) (z : ℝ) (hx : 0 < x) :
    phasevar18Left F z =ᶠ[𝓝 x] F := by
  filter_upwards [Ioi_mem_nhds hx] with t ht
  exact if_neg (ne_of_gt ht)

theorem phasevar18_left (ht : Tendsto F (𝓝[>] 0) (𝓝 z))
    (hc : ∀ t ∈ Ioc (0:ℝ) a, ContinuousAt F t) :
    ContinuousOn (phasevar18Left F z) (Icc 0 a) := by
  intro t h
  rcases h.1.eq_or_lt with he|hp
  · subst t
    have h₀ : ContinuousWithinAt (phasevar18Left F z) (Ioi 0) 0 := by
      rw [ContinuousWithinAt,show phasevar18Left F z 0 = z from if_pos rfl]
      apply ht.congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (if_neg (ne_of_gt hy)).symm
    exact (continuousWithinAt_Ioi_iff_Ici.mp h₀).mono Icc_subset_Ici_self
  exact ((hc t ⟨hp,h.2⟩).congr (phasevar18_germ F z hp).symm).continuousWithinAt

end Selection
