import Stable11Mass

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

variable {n k : ℕ} {α a h e T : ℝ}

theorem stable11_mono (ha : 1 < a) (hu : a ≤ α) (he : 0 < e) (hl : e ≤ h) :
    stable11Part a e ≤ stable11Part α h := by
  have hb : 1 < α := ha.trans_le hu
  apply sub_le_sub_left
  rw [exp_le_exp,div_le_div_iff₀ (by linarith : 0 < α) (by linarith : 0 < a)]
  have h1 := mul_le_mul_of_nonpos_left hl (sub_nonpos.mpr hb.le)
  linarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ a by linarith),
    mul_le_mul_of_nonneg_right hu he.le]

def stable11Count (T : ℝ) : ℕ := ⌈log (1/2) / log (gaussianPhi T)⌉₊

theorem stable11_probability (hn : stable11Count T ≤ n) : gaussianPhi T ^ n ≤ 1/2 := by
  have hp := gaussianPhi_pos T
  have hq := gaussianPhi_lt_one T
  have hx := Nat.ceil_le.mp hn
  have hl := (div_le_iff_of_neg (log_neg hp hq)).mp hx
  rw [← log_le_log_iff (pow_pos hp n) (by norm_num : (0:ℝ) < 1/2),log_pow]
  exact hl

theorem stable11_cap [NeZero k] {p : Fin k → ℝ} (hp : Law p) :
    gaussianWidth p ≤ gaussianWidth (nearUniform k) := by
  have hq := nearUniform_law (NeZero.pos k)
  obtain ⟨q,hq',hm⟩ := (isCompact_stdSimplex (Fin k)).exists_isMaxOn
    ⟨nearUniform k,hq⟩ (gaussianWidth_continuous k)
  have hqu : q = nearUniform k := by
    ext i
    simpa only [nearUniform,one_div] using simplex_max_uniform
      (gaussianWidth_strictConcave k) gaussianWidth_perm hq' hm i
  exact (isMaxOn_iff.mp hm p hp).trans_eq (congrArg gaussianWidth hqu)

end Selection
