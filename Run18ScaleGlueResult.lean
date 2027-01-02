import Run18ScaleGlueDeriv

/-! The constant extension is continuously differentiable with an explicitly extended derivative. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {p q : ℝ → ℝ} {L t : ℝ}

theorem scaleglue18_continuous (hp : Tendsto p (𝓝[<] (1:ℝ)) (𝓝 L))
    (hc : ∀ t < 1, ContinuousAt p t) : Continuous (scaleglue18F p L) := by
  apply continuous_iff_continuousAt.2
  intro t
  rcases lt_trichotomy t 1 with h|rfl|h
  · exact (hc t h).congr (scaleglue18_left p L h).symm
  · exact scaleglue18_cont hp
  exact continuousAt_const.congr (scaleglue18_right p L h).symm

theorem scaleglue18_result (hp : Tendsto p (𝓝[<] (1:ℝ)) (𝓝 L))
    (hd : ∀ t < 1, HasDerivAt p (q t) t) (hq : Tendsto q (𝓝[<] (1:ℝ)) (𝓝 0))
    (hc : ∀ t < 1, ContinuousAt q t) :
    ContDiff ℝ 1 (scaleglue18F p L) ∧ deriv (scaleglue18F p L) = scaleglue18F q 0 := by
  have h := scaleglue18_deriv hp hd hq
  have he := funext (fun t => (h t).deriv)
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun t => (h t).differentiableAt,?_⟩,he⟩
  rw [he]
  exact scaleglue18_continuous hq hc

end Selection
