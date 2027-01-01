import Run18DropFirst
import Run18DropUniform

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {c δ : ℝ}

theorem drop18_first_bound (hc : 0 < c) (hu : c < dagger18Z-floor18Z) (hδ : 0 < δ) :
    ∀ᶠ b in 𝓝[>] (0:ℝ), IsLeast (drop18Dims b c) (drop18First b c) ∧
      |2*b*log (drop18First b c)-(floor18Z+c)| < δ := by
  let ε := min (δ/5) (min (c/2) ((dagger18Z-floor18Z-c)/3))
  have he : 0 < ε := lt_min (by positivity) (lt_min (by positivity)
    (by linarith only [hu]))
  have he₁ : ε ≤ δ/5 := min_le_left _ _
  have he₂ : ε ≤ c/2 := (min_le_right _ _).trans (min_le_left _ _)
  have he₃ : ε ≤ (dagger18Z-floor18Z-c)/3 := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [drop18_ready he,(tendsto_order.mp (floor18_mesh_limit rare18_zero)).2 _ he]
    with b s hb
  obtain ⟨hm,hl,ht⟩ := s.first (by linarith only [he₂] : 2*ε ≤ c) (by linarith only [he₃])
  change 2*b*log 2 < ε at hb
  unfold floor18U at hl ht
  exact ⟨hm,abs_lt.mpr ⟨by linarith only [hl,he₁,he],by linarith only [ht,hb,he₁,he]⟩⟩

theorem drop18_first_limit (hc : 0 < c) (hu : c < dagger18Z-floor18Z) :
    (∀ᶠ b in 𝓝[>] (0:ℝ), IsLeast (drop18Dims b c) (drop18First b c)) ∧
    Tendsto (fun b : ℝ => 2*b*log (drop18First b c)) (𝓝[>] 0) (𝓝 (floor18Z+c)) := by
  refine ⟨(drop18_first_bound hc hu zero_lt_one).mono fun _ hi => hi.1,?_⟩
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [drop18_first_bound hc hu hδ] with b hi
  rw [Real.dist_eq]
  exact hi.2

end Selection
