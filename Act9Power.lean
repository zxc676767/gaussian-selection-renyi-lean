import Act9Affine
import Mix9Power

noncomputable section
open Set Real MeasureTheory Filter
namespace Selection

/-- A maximizer over the indicated regular changes of density, including
the case of an active score constraint, is a truncated power profile up to a null set. -/
theorem act9_power {x : ℝ} (hx : 0 ≤ x) {p : ℝ → ℝ}
    (hp : Monotone p) (hb : BddAbove (range p)) (hn : ∀ t, 0 ≤ p t)
    [IsProbabilityMeasure (osc9Measure x p)]
    {m q r : ℝ} (he : ∫ t, millsL t ∂osc9Measure x p = m)
    (hg : ∫ t, millsQ t ∂osc9Measure x p = q)
    (hr : ∫ t, wr9R t ∂osc9Measure x p = r)
    (hm : m ≤ 5) {f : ℝ → ℝ}
    (hl : ∀ t, (∃ u < t, 0 < p u) → log (p t) = f (osc9Z x t))
    (hf : ConcaveOn ℝ (mix9Domain x p) f)
    (h : Mix9Win (osc9Measure x p) x (mix9Domain x p) f m q r) :
    ∃ C k : ℝ, 0 < C ∧ 1 ≤ k ∧
      ∀ᵐ t : ℝ, osc9Density x p t =
        {v : ℝ | ∃ u < v, 0 < p u}.indicator
          (fun v => C*gaussianOmega v*gaussianPhi (v-x)^k) t := by
  obtain ⟨k,d,hk,hd⟩ := act9_affine hx hp hb hn he hg hr hm hf
    (hf.continuousOn (mix9_open x p)) (mix9_incr hp hl) (fun _ hz => hz) h
  refine ⟨exp d,k+1,exp_pos _,le_add_of_nonneg_left hk,?_⟩
  filter_upwards [mix9_interior hn] with t ht
  rcases ht with ht|ht
  · rw [indicator_of_mem (show t ∈ {v : ℝ | ∃ u < v, 0 < p u} from ht),osc9Density]
    have ht' : 0 < p t := by
      obtain ⟨u,hu,hp'⟩ := ht
      exact hp'.trans_le (hp hu.le)
    have hpt := (hl t ht).trans (hd _ ⟨t,rfl,ht⟩)
    rw [← exp_log ht',hpt,exp_add,osc9Z,mul_comm k,← Real.rpow_def_of_pos (gaussianPhi_pos _),
      Real.rpow_add (gaussianPhi_pos _),Real.rpow_one]
    ring
  have hnt : t ∉ {v : ℝ | ∃ u < v, 0 < p u} := by
    rintro ⟨u,hu,hp'⟩
    exact (not_lt_of_ge (hp hu.le)) (ht.trans_lt hp')
  rw [indicator_of_not_mem hnt,osc9Density,ht,mul_zero]

end Selection
