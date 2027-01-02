import Run18TailMomentEntropy

/-! Exact range of the conditional moment in each finite alphabet. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {u h w m v z : ℝ}

def tailspectrum18A (n : ℕ) (u : ℝ) := exp (-(u*log n))

theorem tailspectrum18_min (hn : 0 < n) (hu : 0 < u) :
    tailspectrum18A n u ∈ Ioc (0:ℝ) 1 := by
  have hl := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  exact ⟨exp_pos _,exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hu.le hl))⟩

theorem tailspectrum18_bound {q : Fin n → ℝ} (hq : Law q) (hu : 0 < u) :
    tailmoment18K u q ∈ Icc (tailspectrum18A n u) 1 := by
  have ha := lt_add_of_pos_right (1:ℝ) hu
  refine ⟨?_,power_sum_le_one hq ha⟩
  rw [tailmoment18_entropy hq hu,tailspectrum18A,exp_le_exp,neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (entropy_le_log hq ha) hu.le

theorem tailspectrum18_realize (hn : 0 < n) (hu : 0 < u)
    (hw : w ∈ Icc (tailspectrum18A n u) 1) :
    ∃ q : Fin n → ℝ, Law q ∧ tailmoment18K u q = w := by
  have hp := (tailspectrum18_min hn hu).1.trans_le hw.1
  have hl := log_le_log (exp_pos (-(u*log n))) hw.1
  rw [log_exp] at hl
  have hh : -log w/u ∈ Icc 0 (log n) := by
    refine ⟨div_nonneg (neg_nonneg.mpr (log_nonpos hp.le hw.2)) hu.le,?_⟩
    rw [div_le_iff₀ hu]
    linarith only [hl]
  obtain ⟨q,hq,he⟩ := (entropy_attainable_iff hn (lt_add_of_pos_right _ hu) _).mpr hh
  refine ⟨q,hq,?_⟩
  rw [tailmoment18_entropy hq hu,he,mul_div_cancel₀ _ hu.ne',neg_neg,exp_log hp]

end Selection
