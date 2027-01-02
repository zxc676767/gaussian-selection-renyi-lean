import Run18PhaseRemoveRoots
import Run18PhaseRemoveFill

/-! Both densities are continuous away from the finite stationary set. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F g W : ℝ → ℝ} {a x : ℝ} {upper : Bool}
open MeasureTheory

theorem phaseremove18_regular (hf : AnalyticAt ℝ F a) (hne : F a ≠ 0)
    (hw : AnalyticAt ℝ W a) (hg : ContDiff ℝ 1 g) :
    ContinuousAt (phasearc18R F) a ∧ ContinuousAt (phasemoment18Weight F W g) a := by
  have h₀ := hf.continuousAt
  have h₁ := (phaselog18_deriv hf).continuousAt
  have h₂ := (phaselog18_deriv (phaselog18_deriv hf)).continuousAt
  have hn : F a ^ 2 + deriv F a ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hne) (sq_nonneg _)).ne'
  have hR : ContinuousAt (phasearc18R F) a :=
    ((h₁.pow 2).sub (h₀.mul h₂)).div
      (continuousAt_const.mul ((h₀.pow 2).add (h₁.pow 2))) (mul_ne_zero Real.pi_ne_zero hn)
  have hθ : ContinuousAt (phasearc18Theta F) a :=
    (phasearc18_smooth hf hne).continuousAt
  have hg' : ContinuousAt (fun t => deriv g (W t)) a :=
    (hg.continuous_deriv le_rfl).continuousAt.comp hw.continuousAt
  exact ⟨hR,((hg.continuous.continuousAt.comp hw.continuousAt).mul hR).sub
    ((hg'.mul (phaselog18_deriv hw).continuousAt).mul hθ)⟩

theorem phaseremove18_weight (ha : 1 < α) (hr : Orbit11Row upper k l m)
    (hl : 0 < l) (R : Orbit11Root k l m α h u) :
    ∃ r : ℕ, ∃ G : ℝ → ℝ, AnalyticAt ℝ G u ∧ G u ≠ 0 ∧
      (phasechart18F k l m α h =ᶠ[𝓝 u] (fun t => (t-u)^(r+1) * G t)) ∧
      Tendsto (phasearc18R (phasechart18F k l m α h)) (𝓝[≠] u)
        (𝓝 (1 / (π * ((r+1 : ℕ) : ℝ)))) ∧
      ∀ g : ℝ → ℝ, ContDiff ℝ 1 g →
        Tendsto (phasemoment18K k l m α h g) (𝓝[≠] u)
          (𝓝 (g (orbit11Track k l m α h u) / (π * ((r+1 : ℕ) : ℝ)))) := by
  obtain ⟨r,G,hG,hne,hp,ht⟩ := phaseremove18_roots ha hr hl R
  refine ⟨r,G,hG,hne,hp,ht,?_⟩
  intro g hg
  have hw := phasewidth18_interior ha R.shape.left hl R.shape.right R.lo R.hi u
    ⟨R.shape.middle,R.shape.bound⟩
  have hθ := phaseremove18_jump hw (phaseremove18_critical ha hl R) hg (phasechart18F k l m α h)
  have ht' := ((hg.continuous.continuousAt.comp hw.continuousAt).tendsto.mono_left
    (nhdsWithin_le_nhds (s:={u}ᶜ))).mul ht
  simpa only [phasemoment18K,phasemoment18Weight,Function.comp_apply,mul_one_div,sub_zero]
    using ht'.sub (hθ.mono_left nhdsWithin_le_nhds)

end Selection
