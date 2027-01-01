import Run18ValleyArea

/-! The area in the test is a genuine two-dimensional Lebesgue
integral. No regularity of the curve outside the interval is used. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace Selection


variable {f : ℝ → ℝ} {W t : ℝ}

theorem valley18_measurable (hw : 0 ≤ W) (hf : ContinuousOn f (Icc 0 W)) :
    MeasurableSet (valley18Patch f W t) := by
  let g : ℝ → ℝ := f ∘ fun x => min (max 0 x) W
  have hg : Continuous g := by
    apply hf.comp_continuous
    · exact (continuous_const.max continuous_id).min continuous_const
    exact fun _ => ⟨le_min (le_max_left _ _) hw,min_le_right _ _⟩
  have hh (x) (hx : x ∈ Icc 0 W) : g x = f x := by
    simp only [g,Function.comp_apply,max_eq_right hx.1,min_eq_left hx.2]
  have he : valley18Patch f W t = valley18Patch g W t := by
    ext ⟨x,y⟩
    simp only [valley18Patch,mem_setOf_eq]
    by_cases h : 0 ≤ x ∧ x < y ∧ y ≤ W
    · obtain ⟨hx,hxy,hy⟩ := h
      rw [hh x ⟨hx,hxy.le.trans hy⟩,hh y ⟨hx.trans hxy.le,hy⟩]
    exact iff_of_false (fun q => h ⟨q.1,q.2.1,q.2.2.1⟩) (fun q => h ⟨q.1,q.2.1,q.2.2.1⟩)
  rw [he]
  have h₁ : Measurable (fun p : ℝ × ℝ => g p.1) := hg.measurable.comp measurable_fst
  have h₂ : Measurable (fun p : ℝ × ℝ => g p.2) := hg.measurable.comp measurable_snd
  exact (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_snd).inter
    ((measurableSet_le measurable_snd measurable_const).inter
    ((measurableSet_lt h₂ measurable_const).inter (measurableSet_le h₂ h₁))))

theorem valley18_integral (hw : 0 ≤ W) (hf : ContinuousOn f (Icc 0 W)) :
    valley18Area f W t =
      ∫ p, (valley18Patch f W t).indicator (fun _ => (1:ℝ)) p := by
  rw [integral_indicator_const _ (valley18_measurable hw hf),smul_eq_mul,mul_one]
  rfl

end Selection
