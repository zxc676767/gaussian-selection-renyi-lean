import Run18TurnInt

/-! Differentiation of the expected smoothed maximum.
An integrable envelope is valid on the whole real line. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsFiniteMeasure μ] {A B : Ω → Fin n → ℝ}

omit [NeZero n] in
theorem turn18_path_int (ha : ∀ i, Integrable (fun z => A z i) μ)
    (hb : ∀ i, Integrable (fun z => B z i) μ) (d : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    Integrable (fun z => turn18Path A B d t z i) μ :=
  (((ha i).const_mul (cos t)).add ((hb i).const_mul (sin t))).add (integrable_const (d i))

theorem turn18_grad_int (ha : ∀ i, Integrable (fun z => A z i) μ)
    (hb : ∀ i, Integrable (fun z => B z i) μ) (d : Fin n → ℝ) (t : ℝ) :
    Integrable (turn18Grad A B d t) μ := by
  have hx := turn18_path_int ha hb d t
  exact ((turn18_mean_int hx ha).const_mul (-sin t)).add ((turn18_mean_int hx hb).const_mul _)

theorem turn18_under (ha : ∀ i, Integrable (fun z => A z i) μ)
    (hb : ∀ i, Integrable (fun z => B z i) μ) (d : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s => ∫ z, gibbs18F (turn18Path A B d s z) ∂μ)
      (∫ z, turn18Grad A B d t z ∂μ) t := by
  have h : Integrable (turn18Bound A B) μ :=
    (integrable_finset_sum _ (fun i _ => (ha i).abs)).add
      (integrable_finset_sum _ (fun i _ => (hb i).abs))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s z => gibbs18F (turn18Path A B d s z)) (F' := turn18Grad A B d)
    (bound := turn18Bound A B) zero_lt_one
    (Eventually.of_forall fun s => turn18_meas (turn18_path_int ha hb d s))
    (turn18_int (turn18_path_int ha hb d t)) (turn18_grad_int ha hb d t).aestronglyMeasurable
    ?_ h (Eventually.of_forall fun z s _ => turn18_deriv A B d s z)).2
  exact Eventually.of_forall fun z s _ => by
    simpa only [Real.norm_eq_abs] using turn18_bound A B d s z

end Selection
