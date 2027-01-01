import Run18TurnPath

/-! Integrability on an arbitrary finite measure space. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsFiniteMeasure μ] {X V : Ω → Fin n → ℝ}

omit [NeZero n] [IsFiniteMeasure μ] in
theorem turn18_vector (hx : ∀ i, Integrable (fun z => X z i) μ) :
    AEMeasurable X μ := by
  let f := fun (z : Ω) i => (hx i).aestronglyMeasurable.mk (fun w => X w i) z
  have hh : Measurable f := measurable_pi_iff.mpr (fun i =>
    ((hx i).aestronglyMeasurable.stronglyMeasurable_mk).measurable)
  apply hh.aemeasurable.congr
  have he : ∀ᵐ z ∂μ, ∀ i, X z i = f z i := ae_all_iff.mpr
    (fun i => (hx i).aestronglyMeasurable.ae_eq_mk)
  exact he.mono (fun _ h => (funext h).symm)

omit [IsFiniteMeasure μ] in
theorem turn18_meas (hx : ∀ i, Integrable (fun z => X z i) μ) :
    AEStronglyMeasurable (fun z => gibbs18F (X z)) μ := by
  have hh : AEMeasurable X μ := turn18_vector hx
  exact ((gibbs18_F n).measurable.comp_aemeasurable hh).aestronglyMeasurable

theorem turn18_int (hx : ∀ i, Integrable (fun z => X z i) μ) :
    Integrable (fun z => gibbs18F (X z)) μ := by
  have hi : Integrable (fun z => topValue (X z)) μ := by
    let F := fun i z => X z i
    have ht : Integrable (Finset.univ.sup' Finset.univ_nonempty F) μ :=
      Finset.sup'_induction Finset.univ_nonempty F (p := fun f => Integrable f μ)
        (fun _ h _ g => h.sup g) (fun i _ => hx i)
    have he : Finset.univ.sup' Finset.univ_nonempty F = fun z => topValue (X z) :=
      funext fun z => Finset.sup'_apply Finset.univ_nonempty F z
    exact he ▸ ht
  apply (hi.abs.add (integrable_const |log (n:ℝ)|)).mono' (turn18_meas hx)
  filter_upwards with z
  rw [Real.norm_eq_abs]
  change |gibbs18F (X z)| ≤ |topValue (X z)| + |log (n:ℝ)|
  obtain ⟨hl,hu⟩ := gibbs18_window (X z)
  exact abs_le.mpr ⟨by linarith only [hl,neg_le_abs (topValue (X z)),abs_nonneg (log n)],
    hu.trans (add_le_add (le_abs_self _) (le_abs_self _))⟩

omit [IsFiniteMeasure μ] in
theorem turn18_mean_int (hx : ∀ i, Integrable (fun z => X z i) μ)
    (hv : ∀ i, Integrable (fun z => V z i) μ) :
    Integrable (fun z => gibbs18Mean (X z) (V z)) μ := by
  have hh : AEMeasurable X μ := turn18_vector hx
  exact integrable_finset_sum _ (fun i _ => (hv i).bdd_mul
    ((gibbs18_W i).measurable.comp_aemeasurable hh).aestronglyMeasurable
    ⟨1,fun z => by simpa only [Real.norm_eq_abs] using gibbs18_unit (X z) i⟩)

end Selection
