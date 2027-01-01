import Run18BinaryContract
import Run18BinaryStop

/-! Centering does not change the strict comparison of every pair
of quantiles. -/
noncomputable section
open MeasureTheory Set
namespace Selection

variable {ι : Type*} [Fintype ι] [Nontrivial ι] {μ : Measure ℝ} [IsProbabilityMeasure μ]

theorem bin18_q_int (a : ι → ℝ) (hi : Integrable (fun x : ℝ => x) μ) :
    Integrable (bin18Q a) μ := by
  apply (hi.norm.add (integrable_const ‖bin18Q a 0‖)).mono'
    (bin18_lipschitz a).continuous.aestronglyMeasurable
  filter_upwards with x
  have hd := (bin18_lipschitz a).dist_le_mul x 0
  rw [NNReal.coe_one,one_mul,dist_zero_right,dist_eq_norm] at hd
  exact (sub_le_iff_le_add.mp ((norm_sub_norm_le _ _).trans hd))

def bin18Centered (μ : Measure ℝ) (a : ι → ℝ) (x : ℝ) :=
  bin18Q a x - ((∫ t, bin18Q a t ∂μ) - ∫ t, t ∂μ)

theorem bin18_centered (a : ι → ℝ) (hi : Integrable (fun x : ℝ => x) μ) :
    Integrable (bin18Centered μ a) μ ∧
    (∫ x, bin18Centered μ a x ∂μ) = (∫ x, x ∂μ) ∧
    Monotone (bin18Centered μ a) ∧ StrictAnti (fun x => bin18Centered μ a x-x) := by
  have hf := bin18_q_int a hi
  refine ⟨hf.sub (integrable_const _),?_,?_,?_⟩
  · unfold bin18Centered
    rw [integral_sub hf (integrable_const _),integral_const]
    simp
  · intro x y h
    exact sub_le_sub_right ((bin18_increase a).monotone h) _
  intro x y h
  unfold bin18Centered
  dsimp only
  linarith only [bin18_contract a h]

theorem bin18_comparison (a : ι → ℝ) (hi : Integrable (fun x : ℝ => x) μ)
    {z : ℝ} (hu : 0 < μ (Ioi z)) (hl : 0 < μ (Iio z)) :
    (∫ x, max (bin18Centered μ a x-z) 0 ∂μ) < ∫ x, max (x-z) 0 ∂μ := by
  obtain ⟨hf,he,hm,ha⟩ := bin18_centered a hi
  exact bin18_stop hi hf he hm ha hu hl

end Selection
