import Mathlib.MeasureTheory.Integral.SetIntegral

/-! Offset certificates for arbitrary integrable finite experiments.
The probability space can include independent randomization for the rule.
The mass vector is the actual pushforward law of the measurable selector. -/

noncomputable section

open MeasureTheory

namespace Selection

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

/-- Probability of choosing label i. -/
def pickMass (μ : Measure Ω) (I : Ω → Fin n) (i : Fin n) : ℝ :=
  (μ {ω | I ω = i}).toReal

theorem pickMass_nonneg (μ : Measure Ω) (I : Ω → Fin n) (i : Fin n) :
    0 ≤ pickMass μ I i :=
  ENNReal.toReal_nonneg

theorem pickFiber {I : Ω → Fin n} (hI : Measurable I) (i : Fin n) :
    MeasurableSet {ω | I ω = i} :=
  (measurableSet_singleton i).preimage hI

omit [MeasurableSpace Ω] in
/-- Sum the selected payoff by disjoint fibers. -/
theorem pickByFibers (Z : Fin n → Ω → ℝ) (I : Ω → Fin n) :
    (fun ω => Z (I ω) ω) =
      fun ω => ∑ i, ({v | I v = i} : Set Ω).indicator (Z i) ω := by
  funext ω
  rw [Finset.sum_eq_single (I ω)]
  · exact (Set.indicator_of_mem (show ω ∈ {v | I v = I ω} from rfl) _).symm
  · intro i _ hi
    exact Set.indicator_of_not_mem (show ω ∉ {v | I v = i} from Ne.symm hi) _
  · exact fun h => (h (Finset.mem_univ _)).elim

variable {μ : Measure Ω} {Z : Fin n → Ω → ℝ} {I : Ω → Fin n}

theorem pickIntegrable (hZ : ∀ i, Integrable (Z i) μ) (hI : Measurable I) :
    Integrable (fun ω => Z (I ω) ω) μ := by
  rw [pickByFibers Z I]
  exact integrable_finset_sum _ fun i _ => (hZ i).indicator (pickFiber hI i)

variable [IsProbabilityMeasure μ]

theorem pickExpectation (hI : Measurable I) (c : Fin n → ℝ) :
    (∫ ω, c (I ω) ∂μ) = ∑ i, pickMass μ I i * c i := by
  let F : Fin n → Ω → ℝ := fun i _ => c i
  change (∫ ω, F (I ω) ω ∂μ) = _
  rw [pickByFibers F I, integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro i _
    exact integral_indicator_const (c i) (pickFiber hI i)
  · exact fun i _ => (integrable_const (c i)).indicator (pickFiber hI i)

theorem pickMass_sum (μ : Measure Ω) [IsProbabilityMeasure μ] (hI : Measurable I) :
    ∑ i, pickMass μ I i = 1 := by
  simpa using (pickExpectation (μ := μ) hI (fun _ => 1)).symm

theorem shiftedPick (hZ : ∀ i, Integrable (Z i) μ) (hI : Measurable I) (c : Fin n → ℝ) :
    (∫ ω, Z (I ω) ω + c (I ω) ∂μ) =
      (∫ ω, Z (I ω) ω ∂μ) + ∑ i, pickMass μ I i * c i := by
  have hc : Integrable (fun ω => c (I ω)) μ :=
    pickIntegrable (Z := fun i _ => c i) (fun i => integrable_const (c i)) hI
  rw [integral_add (pickIntegrable hZ hI) hc, pickExpectation hI c]

theorem shiftedIntegrable (hZ : ∀ i, Integrable (Z i) μ) (hI : Measurable I)
    (c : Fin n → ℝ) : Integrable (fun ω => Z (I ω) ω + c (I ω)) μ :=
  pickIntegrable (Z := fun i ω => Z i ω + c i)
    (fun i => (hZ i).add (integrable_const _)) hI

variable [NeZero n]

def topValue (x : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty x

theorem le_topValue (x : Fin n → ℝ) (i : Fin n) : x i ≤ topValue x :=
  Finset.le_sup' x (Finset.mem_univ i)

theorem topValue_le {x : Fin n → ℝ} {b : ℝ} (h : ∀ i, x i ≤ b) : topValue x ≤ b :=
  Finset.sup'_le Finset.univ_nonempty x (fun i _ => h i)

theorem topValue_attained (x : Fin n → ℝ) : ∃ i, x i = topValue x := by
  obtain ⟨i, _, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
  exact ⟨i, h.symm⟩

def surplus (μ : Measure Ω) (Z : Fin n → Ω → ℝ) (c : Fin n → ℝ) : ℝ :=
  ∫ ω, topValue (fun i => Z i ω + c i) ∂μ

theorem topIntegrable (hZ : ∀ i, Integrable (Z i) μ) (c : Fin n → ℝ) :
    Integrable (fun ω => topValue (fun i => Z i ω + c i)) μ := by
  let F : Fin n → Ω → ℝ := fun i ω => Z i ω + c i
  have h : Integrable (Finset.univ.sup' Finset.univ_nonempty F) μ :=
    Finset.sup'_induction Finset.univ_nonempty F (p := fun f => Integrable f μ)
      (fun _ hf _ hg => hf.sup hg) (fun i _ => (hZ i).add (integrable_const _))
  have he : Finset.univ.sup' Finset.univ_nonempty F =
      (fun ω => topValue (fun i => Z i ω + c i)) :=
    funext fun ω => Finset.sup'_apply Finset.univ_nonempty F ω
  exact he ▸ h

/-- Weak duality for every offset and every measurable index. -/
theorem selectionBound (hZ : ∀ i, Integrable (Z i) μ) (hI : Measurable I)
    (c : Fin n → ℝ) :
    (∫ ω, Z (I ω) ω ∂μ) ≤ surplus μ Z c - ∑ i, pickMass μ I i * c i := by
  rw [le_sub_iff_add_le, ← shiftedPick hZ hI c]
  exact integral_mono (shiftedIntegrable hZ hI c) (topIntegrable hZ c)
    (fun ω => le_topValue (fun i => Z i ω + c i) (I ω))

/-- A sharp dual certificate is equivalent to pointwise maximization almost everywhere. -/
theorem selectionEq_iff (hZ : ∀ i, Integrable (Z i) μ) (hI : Measurable I)
    (c : Fin n → ℝ) :
    ((∫ ω, Z (I ω) ω ∂μ) = surplus μ Z c - ∑ i, pickMass μ I i * c i) ↔
      (∀ᵐ ω ∂μ, Z (I ω) ω + c (I ω) = topValue (fun i => Z i ω + c i)) := by
  let U := fun ω => topValue (fun i => Z i ω + c i)
  let V := fun ω => Z (I ω) ω + c (I ω)
  have hu : Integrable U μ := topIntegrable hZ c
  have hv : Integrable V μ := shiftedIntegrable hZ hI c
  have h : 0 ≤ᵐ[μ] U - V := Filter.Eventually.of_forall fun ω =>
    sub_nonneg.mpr (le_topValue (fun i => Z i ω + c i) (I ω))
  rw [eq_sub_iff_add_eq, ← shiftedPick hZ hI c]
  constructor
  · intro he
    have hz : (∫ ω, U ω - V ω ∂μ) = 0 := by
      rw [integral_sub hu hv]
      exact sub_eq_zero.mpr he.symm
    have ha := (integral_eq_zero_iff_of_nonneg_ae h (hu.sub hv)).mp hz
    exact ha.mono (fun _ hx => (sub_eq_zero.mp hx).symm)
  · exact fun hwin => integral_congr_ae hwin

/-- A rule maximizing the shifted scores wins against every rule with the same law. -/
theorem selectionOptimal (hZ : ∀ i, Integrable (Z i) μ) (hI : Measurable I)
    (c : Fin n → ℝ)
    (hwin : ∀ᵐ ω ∂μ, Z (I ω) ω + c (I ω) = topValue (fun i => Z i ω + c i))
    {J : Ω → Fin n} (hJ : Measurable J) (hm : pickMass μ J = pickMass μ I) :
    (∫ ω, Z (J ω) ω ∂μ) ≤ (∫ ω, Z (I ω) ω ∂μ) := by
  rw [(selectionEq_iff hZ hI c).mpr hwin, ← hm]
  exact selectionBound hZ hJ c

/-- The least dual value is attained and equals the reward of any certified rule. -/
theorem selectionMin (hZ : ∀ i, Integrable (Z i) μ) (hI : Measurable I)
    (c : Fin n → ℝ)
    (hwin : ∀ᵐ ω ∂μ, Z (I ω) ω + c (I ω) = topValue (fun i => Z i ω + c i)) :
    IsLeast (Set.range (fun d : Fin n → ℝ => surplus μ Z d - ∑ i, pickMass μ I i * d i))
      (∫ ω, Z (I ω) ω ∂μ) := by
  refine ⟨⟨c, ((selectionEq_iff hZ hI c).mpr hwin).symm⟩, ?_⟩
  rintro _ ⟨d, rfl⟩
  exact selectionBound hZ hI d

/-- Strong duality given a certificate, with both extrema attained. -/
theorem selectionDuality (hZ : ∀ i, Integrable (Z i) μ) (hI : Measurable I)
    (c : Fin n → ℝ)
    (hwin : ∀ᵐ ω ∂μ, Z (I ω) ω + c (I ω) = topValue (fun i => Z i ω + c i)) :
    sSup {r : ℝ | ∃ J : Ω → Fin n, Measurable J ∧ pickMass μ J = pickMass μ I ∧
        (∫ ω, Z (J ω) ω ∂μ) = r} =
    sInf (Set.range (fun d : Fin n → ℝ => surplus μ Z d - ∑ i, pickMass μ I i * d i)) := by
  rw [(selectionMin hZ hI c hwin).csInf_eq]
  apply IsGreatest.csSup_eq
  refine ⟨⟨I, hI, rfl, rfl⟩, ?_⟩
  rintro _ ⟨J, hJ, hm, rfl⟩
  exact selectionOptimal hZ hI c hwin hJ hm

end Selection

