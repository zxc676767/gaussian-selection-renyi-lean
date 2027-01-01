import Run18BarrierTail

/-! A finite center retaining the logarithmic displacement of the maximum. -/
noncomputable section
open Real ProbabilityTheory
namespace Selection

def value18L (k : ℝ) := √(k^2-2*log k)

theorem value18_sq {k : ℝ} (hk : 0 < k) :
    (value18L k)^2 = k^2-2*log k ∧ k^2 ≤ 2*(value18L k)^2 := by
  have h : k^2 ≤ 2*(k^2-2*log k) := by
    linarith only [sq_nonneg (k-2),log_le_sub_one_of_pos hk]
  unfold value18L
  rw [sq_sqrt (by linarith only [h,sq_nonneg k] : 0 ≤ k^2-2*log k)]
  exact ⟨rfl,h⟩

theorem value18_density {m : ℕ} (hm : 1 < m) :
    m * gaussianPDFReal 0 1 (value18L (barrier18K m)) = barrier18C * barrier18K m := by
  have hk : 0 < barrier18K m :=
    sqrt_pos.mpr (mul_pos (by norm_num) (log_pos (by exact_mod_cast hm)))
  have he : -(value18L (barrier18K m))^2/2 = log (barrier18K m) - log (m:ℝ) := by
    rw [(value18_sq hk).1,barrier18_K_sq (by omega)]
    ring
  rw [barrier18_pdf,he,exp_sub,exp_log hk,exp_log (show 0 < (m:ℝ) by positivity),
    mul_left_comm,mul_div_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]

theorem value18_diff {k : ℝ} (hk : 1 ≤ k) :
    0 ≤ k-value18L k ∧ k-value18L k ≤ 2*log k/k := by
  have hp := zero_lt_one.trans_le hk
  have he := (value18_sq hp).1
  have h0 : 0 ≤ value18L k := sqrt_nonneg _
  have h : value18L k ≤ k := sqrt_le_iff.mpr ⟨hp.le,by linarith only [log_nonneg hk]⟩
  refine ⟨sub_nonneg.mpr h,(le_div_iff₀ hp).mpr ?_⟩
  linarith only [he,mul_nonneg h0 (sub_nonneg.mpr h)]

end Selection
