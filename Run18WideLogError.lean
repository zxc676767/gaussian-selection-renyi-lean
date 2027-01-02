import Run18CenterLawEntropy
import Run18RateScaleRatio

/-! On the entropy scale the logarithmic discrepancy between x and its exponential deficit is bounded by x itself. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem widelog18_error (hx : 0 < x) :
    log x - log (1-exp (-x)) ∈ Icc (0:ℝ) x := by
  have hd := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hx))
  have hl : 1-exp (-x) ≤ x := by linarith only [add_one_le_exp (-x)]
  have hr : x ≤ exp x * (1-exp (-x)) := by
    rw [mul_sub,mul_one,← exp_add,add_neg_cancel,exp_zero]
    linarith only [add_one_le_exp x]
  refine ⟨sub_nonneg.mpr (Real.log_le_log hd hl),?_⟩
  have ht := Real.log_le_log hx hr
  rw [Real.log_mul (exp_pos _).ne' hd.ne',Real.log_exp] at ht
  exact sub_le_iff_le_add.mpr ht

theorem widelog18_small (hb : Tendsto b F (𝓝[>] 0)) (hf : Tendsto f F (𝓝[>] 0)) :
    Tendsto (fun i => (log (b i*f i) - log (1-exp (-(b i*f i)))) / ratescale18R (b i))
      F (𝓝 0) := by
  obtain ⟨h0,h1⟩ := tendsto_nhdsWithin_iff.mp hf
  have hu := (ratescale18_div hb).mul h0
  rw [zero_mul] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,h1,ratescale18_pos hb] with i hi hj hk
    exact div_nonneg (widelog18_error (mul_pos hi hj)).1 hk.le
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,h1,ratescale18_pos hb] with i hi hj hk
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (widelog18_error (mul_pos hi hj)).2 hk.le

end Selection
