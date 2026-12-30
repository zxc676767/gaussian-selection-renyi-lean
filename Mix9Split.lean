import Mix9Integrate
import Mix9Clip
import Mix9Push

noncomputable section
open Real Set Filter MeasureTheory
namespace Selection

theorem Mix9Contact.split {S : Set ℝ} {f T : ℝ → ℝ} {a c A D : ℝ}
    (h : Mix9Contact S f a c A D T) (hf : ConcaveOn ℝ S f) (hm : MonotoneOn f S)
    (x : ℝ) {p : ℝ → ℝ}
    (he : ∀ z ∈ S, ∃ t : ℝ, osc9Z x t = z ∧ ∃ u < t, 0 < p u) :
    ∃ (ν : Measure ℝ) (H : ℝ → ℝ), IsProbabilityMeasure ν ∧
      (∀ᵐ t ∂ν, ∃ u < t, 0 < p u) ∧ (∀ t, H (osc9Z x t) = var9Avg x ν t) ∧
      (∀ z ∈ S, 0 ≤ H z) ∧ ConcaveOn ℝ S (fun z => f z+D*H z) ∧
        MonotoneOn (fun z => f z+D*H z) S := by
  have ht s := h.closed (h.inside s)
  obtain ⟨ν,hν,hv,hw⟩ := mix9_push x h.anti ht he
  let H := fun z => ∫ s in (0:ℝ)..1, max (T s-z) 0
  refine ⟨ν,H,hν,hv,fun t => (hw t).symm,?_,?_⟩
  · intro z hz
    obtain ⟨t,rfl,_⟩ := he z hz
    change 0 ≤ ∫ s in (0:ℝ)..1, max (T s-osc9Z x t) 0
    rw [← hw]
    exact var9_avg_nonneg x ν t
  have h1 : ∀ z ∈ S, f z-A*z ≤ f (T 0)-A*T 0 := by
    simpa only [zero_mul,add_zero] using h.globalMax 0 ⟨le_rfl,zero_le_one⟩
  have h2 : ∀ z ∈ S, f z-(A+D)*z ≤ f (T 1)-(A+D)*T 1 := by
    simpa only [one_mul] using h.globalMax 1 ⟨zero_le_one,le_rfl⟩
  simp only [H,h.integrate hf]
  exact mix9_clip hf hm (ht 0) (ht 1) h.base h1 h2

end Selection
