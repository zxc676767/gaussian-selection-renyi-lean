import Run18PhaseRemoveLimit
import Run18PhaseRemoveCritical

/-! Finiteness rules out a zero germ. The full unweighted density and every weighted trace share the same removable coefficient. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F g W : ℝ → ℝ} {a x : ℝ} {upper : Bool}
open MeasureTheory

theorem phaseremove18_roots (ha : 1 < α) (hr : Orbit11Row upper k l m)
    (hl : 0 < l) (R : Orbit11Root k l m α h u) :
    ∃ r : ℕ, ∃ G : ℝ → ℝ, AnalyticAt ℝ G u ∧ G u ≠ 0 ∧
      (phasechart18F k l m α h =ᶠ[𝓝 u] (fun t => (t-u)^(r+1) * G t)) ∧
      Tendsto (phasearc18R (phasechart18F k l m α h)) (𝓝[≠] u)
        (𝓝 (1 / (π * ((r+1 : ℕ) : ℝ)))) := by
  have hu : u ∈ Ioo (0:ℝ) 1 := ⟨R.shape.middle,R.shape.bound⟩
  have hf := phasechart18_interior ha R.shape.left hl R.shape.right R.lo R.hi u hu
  have he := phasechart18_set ha R.shape.left hl R.shape.right R.lo R.hi
  have hz : u ∈ rootdepth18Set (phasechart18F k l m α h) 0 1 := by rw [he]; exact R
  have hn : ¬ ∀ᶠ t in 𝓝 u, phasechart18F k l m α h t = 0 := by
    intro h0
    have hs : {t | Orbit11Root k l m α h t} ∈ 𝓝 u := by
      rw [← he]
      exact inter_mem (Ioo_mem_nhds hu.1 hu.2) h0
    exact infinite_of_mem_nhds u hs (rootfin18_result ha hr h)
  obtain ⟨r,G,hG,hne,hp⟩ := phaselog18_factor hf hz.2 hn
  exact ⟨r,G,hG,hne,hp,phaseremove18_limit hf hG hne hp⟩

end Selection
