import GaussianTies
import Exchangeable
import Mathlib.MeasureTheory.Constructions.Pi

/-! A concrete product space for the Gaussian width. The coordinate process is
independent, and its joint law fixes the width on every other realization. -/

noncomputable section
open MeasureTheory ProbabilityTheory

namespace Selection

def gaussianSpace (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => gaussianReal 0 1)

instance gaussianSpace_probability (n : ℕ) : IsProbabilityMeasure (gaussianSpace n) := by
  unfold gaussianSpace
  infer_instance

/-- A cylinder probability is the product over the restricted coordinates. -/
theorem canonical_rectangle (n : ℕ) (S : Finset (Fin n)) (s : Fin n → Set ℝ) :
    gaussianSpace n (⋂ i ∈ S, (fun x : Fin n → ℝ => x i) ⁻¹' s i) =
      ∏ i ∈ S, gaussianReal 0 1 (s i) := by
  let box := fun i => if i ∈ S then s i else Set.univ
  have he : (⋂ i ∈ S, (fun x : Fin n → ℝ => x i) ⁻¹' s i) = Set.pi Set.univ box := by
    ext x
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro h i
      by_cases hi : i ∈ S
      · simpa only [box, if_pos hi] using h i hi
      · simp [box, hi]
    · intro h i hi
      simpa only [box, if_pos hi] using h i
  rw [he, gaussianSpace, Measure.pi_pi]
  symm
  apply Finset.prod_subset_one_on_sdiff (Finset.subset_univ S)
  · intro i hi
    simp [box, (Finset.mem_sdiff.mp hi).2]
  · intro i hi
    simp [box, hi]

theorem canonical_map (n : ℕ) (i : Fin n) :
    (gaussianSpace n).map (fun x => x i) = gaussianReal 0 1 := by
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs]
  simpa using canonical_rectangle n {i} (fun _ => s)

theorem canonical_indep (n : ℕ) :
    iIndepFun (fun _ => inferInstance) (fun (i : Fin n) (x : Fin n → ℝ) => x i)
      (gaussianSpace n) := by
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro S s hs
  rw [canonical_rectangle n S s]
  apply Finset.prod_congr rfl
  intro i hi
  rw [← Measure.map_apply (measurable_pi_apply i) (hs i hi), canonical_map]

theorem canonical_scores (n : ℕ) :
    (∀ i : Fin n, Integrable (fun x => x i) (gaussianSpace n)) ∧
      Centered (gaussianSpace n) (fun i x => x i) ∧
      TieFree (gaussianSpace n) (fun i x => x i) :=
  standardGaussianScores (canonical_map n) (canonical_indep n)

theorem canonical_exchangeable (n : ℕ) :
    ExchangeableScores (gaussianSpace n) (fun i x => x i) :=
  exchangeable_of_iid (fun i => measurable_pi_apply i) (canonical_indep n)
    (fun i j => (canonical_map n i).trans (canonical_map n j).symm)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} {Z : Fin n → Ω → ℝ}

/-- Any measurable family with the given independent standard normal coordinates
induces exactly the canonical product measure, even on a larger sample space. -/
theorem canonical_joint (hZ : ∀ i, Measurable (Z i))
    (hind : iIndepFun (fun _ => inferInstance) Z μ)
    (hG : ∀ i, μ.map (Z i) = gaussianReal 0 1) :
    μ.map (fun ω i => Z i ω) = gaussianSpace n := by
  have h : μ.map (fun ω i => Z i ω) = Measure.pi (fun i => μ.map (Z i)) :=
    permuted_jointLaw hZ hind (Equiv.refl _)
  rw [h, funext hG]
  rfl

variable [NeZero n]

theorem surplus_canonical (hZ : ∀ i, Measurable (Z i))
    (hind : iIndepFun (fun _ => inferInstance) Z μ)
    (hG : ∀ i, μ.map (Z i) = gaussianReal 0 1) (c : Fin n → ℝ) :
    surplus μ Z c = surplus (gaussianSpace n) (fun i x => x i) c := by
  have hX : Measurable (fun ω i => Z i ω) := measurable_pi_iff.mpr hZ
  rw [← canonical_joint hZ hind hG]
  exact (integral_map hX.aemeasurable (measurable_offsetTop c).aestronglyMeasurable).symm

theorem width_canonical (hZ : ∀ i, Measurable (Z i))
    (hind : iIndepFun (fun _ => inferInstance) Z μ)
    (hG : ∀ i, μ.map (Z i) = gaussianReal 0 1) (p : Fin n → ℝ) :
    width μ Z p = width (gaussianSpace n) (fun i x => x i) p := by
  have hc : cost μ Z id p = cost (gaussianSpace n) (fun i x => x i) id p := by
    funext c
    exact congrArg (fun x => x - ∑ i, p i * c i) (surplus_canonical hZ hind hG c)
  rw [width, hc]
  rfl

end Selection

