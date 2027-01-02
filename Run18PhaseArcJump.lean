import Run18PhaseArcBounds
import Run18PhaseLogResult

/-! The normalized angle jumps by one at every isolated analytic zero. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F g : ℝ → ℝ} {a b c x : ℝ}

theorem phasearc18_jump (ha : AnalyticAt ℝ F a) (hz : F a = 0)
    (hn : ¬ ∀ᶠ x in 𝓝 a, F x = 0) :
    ∃ q : ℝ → ℝ, AnalyticAt ℝ q a ∧
      (phasearc18Theta F =ᶠ[𝓝[<] a] (fun x => -(1/2 : ℝ) + phasearc18Rem a q x)) ∧
      (phasearc18Theta F =ᶠ[𝓝[>] a] (fun x => 1/2 + phasearc18Rem a q x)) := by
  obtain ⟨q,hq,hp,he⟩ := phaselog18_result ha hz hn
  have hpos : ∀ᶠ x in 𝓝 a, 0 < q x := hq.continuousAt.eventually (lt_mem_nhds hp)
  refine ⟨q,hq,?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds,
      hpos.filter_mono nhdsWithin_le_nhds] with x hx he' hx'
    change x < a at hx
    change deriv F x / F x = ((x-a)*q x)⁻¹ at he'
    rw [phasearc18Theta,he',Real.arctan_inv_of_neg
      (mul_neg_of_neg_of_pos (sub_neg.mpr hx) hx'),phasearc18Rem]
    field_simp [Real.pi_ne_zero]
    ring
  filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds,
      hpos.filter_mono nhdsWithin_le_nhds] with x hx he' hx'
  change a < x at hx
  change deriv F x / F x = ((x-a)*q x)⁻¹ at he'
  rw [phasearc18Theta,he',Real.arctan_inv_of_pos
    (mul_pos (sub_pos.mpr hx) hx'),phasearc18Rem]
  field_simp [Real.pi_ne_zero]
  ring

end Selection
