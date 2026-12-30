import Pg9Bound
import Osc9Density

noncomputable section
open Set Real MeasureTheory ProbabilityTheory
namespace Selection

theorem pg9_normal (k : ℕ) : Integrable (fun t : ℝ => gaussianPDFReal 0 1 t * t^k) := by
  have h := (integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)
    (by linarith [Nat.cast_nonneg (α := ℝ) k] : (-1:ℝ) < (k:ℝ))).const_mul ((√(2*π))⁻¹)
  apply h.congr
  filter_upwards with t
  rw [Real.rpow_natCast]
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  ring_nf

theorem pg9_max (k : ℕ) : Integrable (fun t : ℝ => gaussianPDFReal 0 1 t * pg9B t^k) := by
  have h : Integrable (gaussianPDFReal 0 1) := by simpa using pg9_normal 0
  have he : Continuous pg9B := continuous_const.max continuous_id.abs
  apply (h.add (pg9_normal k).abs).mono'
    ((measurable_gaussianPDFReal _ _).mul (he.pow k).measurable).aestronglyMeasurable
  filter_upwards with t
  have ht := gaussianPDFReal_nonneg 0 1 t
  change ‖_‖ ≤ gaussianPDFReal 0 1 t + |gaussianPDFReal 0 1 t*t^k|
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg ht,abs_mul,abs_of_nonneg ht,abs_pow,abs_pow,
    abs_of_nonneg (show 0 ≤ pg9B t from zero_le_one.trans (pg9_one t))]
  unfold pg9B
  rcases le_total 1 |t| with e|e
  · rw [max_eq_right e]
    exact le_add_of_nonneg_left ht
  rw [max_eq_left e,one_pow,mul_one]
  exact le_add_of_nonneg_right (mul_nonneg ht (pow_nonneg (abs_nonneg _) _))

theorem pg9_kernel {x : ℝ} (hx : 0 ≤ x) {p : ℝ → ℝ} (hn : ∀ t, 0 ≤ p t)
    {C : ℝ} (hb : ∀ t, p t ≤ C) (t : ℝ) :
    0 ≤ osc9Density x p t ∧ osc9Density x p t ≤ gaussianPDFReal 0 1 t*C := by
  have hp := gaussianOmega_pos t
  have hq := gaussianPhi_pos (t-x)
  refine ⟨mul_nonneg (mul_pos hp hq).le (hn _),?_⟩
  have he : gaussianOmega t * gaussianPhi (t-x) ≤ gaussianPDFReal 0 1 t := by
    apply (mul_le_mul_of_nonneg_left (gaussianPhi_strict.monotone (sub_le_self t hx)) hp.le).trans
    exact (div_mul_cancel₀ _ (gaussianPhi_pos t).ne').le
  exact mul_le_mul he (hb t) (hn _) (gaussianPDFReal_nonneg _ _ _)

theorem Pg9.integral {x : ℝ} (hx : 0 ≤ x) {p : ℝ → ℝ} (hp : Monotone p)
    (hn : ∀ t, 0 ≤ p t) (hb : BddAbove (range p)) {f : ℝ → ℝ} (hf : Pg9 f) :
    Integrable f (osc9Measure x p) := by
  obtain ⟨C,hC⟩ := hb
  have hm : Measurable (osc9Density x p) := by
    have hc : Continuous gaussianOmega := continuous_iff_continuousAt.mpr
      fun t => (gaussianOmega_deriv t).continuousAt
    have hz : Continuous gaussianPhi := continuous_iff_continuousAt.mpr
      fun t => (gaussianPhi_deriv t).continuousAt
    exact (hc.mul (hz.comp (continuous_id.sub continuous_const))).measurable.mul hp.measurable
  apply (integrable_withDensity_iff_integrable_smul hm.real_toNNReal).mpr
  obtain ⟨hc,k,d,h0,he⟩ := hf
  apply ((pg9_max k).mul_const (C*d)).mono'
    ((hm.real_toNNReal.smul hc.measurable).aestronglyMeasurable)
  filter_upwards with t
  have hu := pg9_kernel hx hn (C := C) (fun u => hC (mem_range_self u)) t
  rw [NNReal.smul_def,smul_eq_mul,Real.coe_toNNReal _ hu.1,Real.norm_eq_abs,abs_mul,abs_of_nonneg hu.1]
  exact (mul_le_mul hu.2 (he t) (abs_nonneg _) (hu.1.trans hu.2)).trans (le_of_eq (by ring))

end Selection
