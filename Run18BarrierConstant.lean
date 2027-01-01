import Run18BarrierSpeed
import Run18BarrierRange

/-! Explicit one-sided estimate with the constant term retained. -/
noncomputable section
open Real
namespace Selection

theorem barrier18_D_range {k : ℝ} (hk : 1 ≤ k)
    (hlk : 2*barrier18B ≤ bin18Lambda*k) :
    0 < barrier18D k ∧ barrier18D k ≤ bin18Lambda := by
  have hp := lt_of_lt_of_le zero_lt_one hk
  obtain ⟨hu,hv⟩ := barrier18_range hk hlk
  have hh := div_pos bin18_lambda (by norm_num : (0:ℝ) < 8)
  have he : barrier18Rate k < 1 := exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hh) hp)
  exact ⟨mul_pos hu (sub_pos.mpr he),
    (mul_le_of_le_one_right hu.le (sub_le_self _ (exp_pos _).le)).trans hv⟩

theorem barrier18_algebra {k : ℝ} (hk : 1 ≤ k)
    (hlk : 2*barrier18B ≤ bin18Lambda*k) :
    (k+barrier18Z k)/barrier18D k ≤ (k+barrier18Z k)/bin18Lambda + barrier18E k := by
  obtain ⟨hu,hv⟩ := barrier18_D_range hk hlk
  have hh := bin18_lambda
  have he : (k+barrier18Z k)/barrier18D k - (k+barrier18Z k)/bin18Lambda =
      (k+barrier18Z k)*(bin18Lambda-barrier18D k)/(bin18Lambda*barrier18D k) := by
    field_simp
    ring
  rw [←sub_le_iff_le_add',he,barrier18E]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith only [barrier18_z_le hk]) (sub_nonneg.mpr hv))
    (mul_pos hh hu).le

variable {n : ℕ} [NeZero n] {a : ℝ}

theorem barrier18_precise (hn : 2 < n) (ha : 1 < a) (hr : Barrier18Race n a)
    (hk : 1 ≤ barrier18K (n-1))
    (hlk : 2*barrier18B ≤ bin18Lambda*barrier18K (n-1)) :
    barrier18T a < (barrier18K (n-1) + barrier18Z (barrier18K (n-1)))/
      barrier18D (barrier18K (n-1)) := by
  let k := barrier18K (n-1)
  have hp : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have he : k^2 = 2*log (↑(n-1 : ℕ) : ℝ) := barrier18_K_sq (by omega)
  have hf : bin18Lambda < 4*(a-1)*k := barrier18_floor hn ha hr hk hlk
  have hg : exp (-((a-1)*log (↑(n-1 : ℕ) : ℝ))) ≤ barrier18Rate k := by
    unfold barrier18Rate
    apply exp_le_exp.mpr
    linarith only [mul_lt_mul_of_pos_right hf hp,congrArg (fun t => (a-1)*t) he]
  rw [lt_div_iff₀ (barrier18_D_range hk hlk).1,barrier18D,←mul_assoc]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hg 1)
    (mul_pos (barrier18_T_pos ha) (barrier18_range hk hlk).1).le).trans_lt
      (barrier18_pinch hn ha hr hk)

theorem barrier18_constant_term (hn : 2 < n) (ha : 1 < a) (hr : Barrier18Race n a)
    (hk : 1 ≤ barrier18K (n-1))
    (hlk : 2*barrier18B ≤ bin18Lambda*barrier18K (n-1)) :
    1/(a-1) < (barrier18K (n-1)+barrier18Z (barrier18K (n-1)))/bin18Lambda -
      1 - log 2/2 + barrier18E (barrier18K (n-1)) := by
  have hh := (barrier18_precise hn ha hr hk hlk).trans_le (barrier18_algebra hk hlk)
  unfold barrier18T at hh
  linarith only [hh]

end Selection
