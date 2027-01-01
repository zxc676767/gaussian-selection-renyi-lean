import Run18MixFace

/-! A dual upper bound requiring domination only on positive coordinates. -/
noncomputable section
open MeasureTheory
namespace Selection

variable {n : ℕ} [NeZero n] {p : Fin n → ℝ}

theorem mix18_major (hp : Law p) (d : Fin n → ℝ) {f : (Fin n → ℝ) → ℝ}
    (hf : Integrable f (gaussianSpace n))
    (he : ∀ (x : Fin n → ℝ) i, 0 < p i → x i + d i ≤ f x) :
    gaussianWidth p ≤ (∫ x, f x ∂gaussianSpace n) - ∑ i, p i*d i := by
  obtain ⟨u,hu⟩ := active_exists hp
  have hz := (canonical_scores n).1
  refine (width_le_faceCost hz hp hu d).trans ?_
  apply sub_le_sub_right
  exact integral_mono (faceB_int hz u d) hf (fun x => topValue_le fun i =>
    he x (u i) (hu.1 i))

theorem mix18_dom (r s : Fin n → Fin n) (a c : Fin n → ℝ) (t : ℝ)
    (hp : Law p) (d : Fin n → ℝ)
    (he : ∀ (x : Fin n → ℝ) i, 0 < p i →
      x i + d i ≤ mix18X r a x - t ∨ x i + d i ≤ mix18X s c x) :
    gaussianWidth p ≤ (∫ x, max (mix18X r a x - mix18X s c x - t) 0 ∂gaussianSpace n)
      - ∑ i, p i*d i := by
  have hx := (mix18_center r a).1
  obtain ⟨hy,hy0⟩ := mix18_center s c
  have hk : Integrable (fun x => max (mix18X r a x - mix18X s c x - t) 0)
      (gaussianSpace n) := ((hx.sub hy).sub (integrable_const t)).pos_part
  have hl : ∀ (x : Fin n → ℝ) i, 0 < p i → x i + d i ≤ mix18X s c x +
      max (mix18X r a x - mix18X s c x - t) 0 := by
    intro x i hi
    rcases he x i hi with h|h
    · linarith only [h,le_max_left (mix18X r a x - mix18X s c x - t) 0]
    exact h.trans (le_add_of_nonneg_right (le_max_right _ _))
  have h := mix18_major hp d (f := fun x => mix18X s c x +
    max (mix18X r a x - mix18X s c x - t) 0) (hy.add hk) hl
  rwa [integral_add hy hk,hy0,zero_add] at h

end Selection
