import Run18BinaryLaw
import GaussianExtrema

/-! Active-label cdf. Repeated copies of a single active coordinate
must be counted just once in the independent product. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Selection

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} [NeZero n] {p : Fin n → ℝ} {r : Fin n → Fin n} {Z : Fin n → Ω → ℝ}

def bin18Face (Z : Fin n → Ω → ℝ) (r : Fin n → Fin n) (a : Fin n → ℝ) (ω : Ω) :=
  topValue (fun i => Z (r i) ω + a (r i))

omit [MeasurableSpace Ω] in
theorem bin18_face_lt (hr : Active p r) (a : Fin n → ℝ) (t : ℝ) :
    {ω | bin18Face Z r a ω < t} =
      ⋂ i ∈ positiveSupport p, Z i ⁻¹' Iio (t - a i) := by
  ext ω
  simp only [bin18Face,topValue,mem_setOf_eq,Finset.sup'_lt_iff,Finset.mem_univ,true_implies,
    mem_iInter,mem_preimage,Set.mem_Iio,lt_sub_iff_add_lt,mem_positiveSupport]
  constructor
  · intro h i hi
    simpa only [hr.2 i hi] using h i
  exact fun h i => h (r i) (hr.1 i)

omit [IsProbabilityMeasure μ] in
theorem bin18_face_dist (hm : ∀ i, Measurable (Z i))
    (hi : iIndepFun (fun _ => inferInstance) Z μ)
    (hg : ∀ i, μ.map (Z i) = gaussianReal 0 1)
    (hr : Active p r) (a : Fin n → ℝ) (t : ℝ) :
    (μ {ω | bin18Face Z r a ω < t}).toReal =
      ∏ i : ↥(positiveSupport p), gaussianPhi (t + -a i) := by
  rw [bin18_face_lt hr, iIndepFun_iff_measure_inter_preimage_eq_mul.mp hi (positiveSupport p)
    (sets := fun i => Iio (t-a i)) (fun _ _ => measurableSet_Iio), ENNReal.toReal_prod]
  rw [← Finset.prod_attach (positiveSupport p)]
  apply Finset.prod_congr rfl
  intro i _
  rw [←Measure.map_apply (hm i) measurableSet_Iio,hg,gaussianPhi,sub_eq_add_neg]

theorem bin18_optimal (hp : Law p) (hr : Active p r)
    (hm : ∀ i, Measurable (Z i)) (hi : iIndepFun (fun _ => inferInstance) Z μ)
    (hg : ∀ i, μ.map (Z i) = gaussianReal 0 1) :
    ∃ a, gaussianWidth p = (∫ ω, bin18Face Z r a ω ∂μ) - ∑ i, p i * a i := by
  obtain ⟨hz,hc,_⟩ := standardGaussianScores hg hi
  obtain ⟨a,ha⟩ := face_minimum hz hc hp hr
  refine ⟨a,?_⟩
  rw [gaussianWidth,← width_canonical hm hi hg, width_eq_faceInf hz hp hr]
  exact IsLeast.csInf_eq ⟨Set.mem_range_self a,by rintro _ ⟨d,rfl⟩;exact ha d⟩

end Selection
