import Run18PhaseLogFactor
import Run18PhaseLogDiff

/-! A logarithmic-derivative normal form for every real analytic zero with nonzero germ, independent of its multiplicity. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F g : ℝ → ℝ} {a b c x : ℝ}

theorem phaselog18_result (ha : AnalyticAt ℝ F a) (hz : F a = 0)
    (hn : ¬ ∀ᶠ x in 𝓝 a, F x = 0) :
    ∃ q : ℝ → ℝ, AnalyticAt ℝ q a ∧ 0 < q a ∧
      (fun x => deriv F x / F x) =ᶠ[𝓝 a] fun x => ((x-a)*q x)⁻¹ := by
  obtain ⟨k,g,hg,hne,he⟩ := phaselog18_factor ha hz hn
  obtain ⟨hq,hv⟩ := phaselog18_ratio hg hne k
  exact ⟨_,hq,by rw [hv]; positivity,phaselog18_local hg he⟩

end Selection
