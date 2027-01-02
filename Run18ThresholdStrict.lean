import Run18ThresholdBase

/-! Fixing the extreme gap, the probability of the middle label
winning is strictly decreasing in its deficit to the leaders. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


theorem threshold18_strict {j : ℕ} (hj : 0 < j) (m : ℕ) (x : ℝ) :
    StrictAnti (fun d => winning18B j m d x) := by
  intro a b h
  have hle (t : ℝ) : 0 < threshold18F j m a x t - threshold18F j m b x t := by
    refine sub_pos.mpr (mul_lt_mul_of_pos_left ?_ (gaussianPDFReal_pos _ _ _ one_ne_zero))
    have he := sub_lt_sub_left h t
    have hl := pow_lt_pow_left₀ (gaussianPhi_strict he) (gaussianPhi_pos _).le hj.ne'
    have hr := pow_le_pow_left₀ (gaussianPhi_pos _).le
      (gaussianPhi_mono (add_le_add he.le (le_refl x))) m
    exact (mul_lt_mul_of_pos_right hl (pow_pos (gaussianPhi_pos (t-b+x)) m)).trans_le
      (mul_le_mul_of_nonneg_left hr (pow_nonneg (gaussianPhi_pos _).le _))
  have hint := threshold18_int j m a x
  have hint' := threshold18_int j m b x
  have hh := integral_pos_of_integrable_nonneg_nonzero
    ((threshold18_cont j m a x).sub (threshold18_cont j m b x))
    (hint.sub hint') (fun t => (hle t).le) (x := 0) (hle 0).ne'
  simp only [Pi.sub_apply,integral_sub hint hint'] at hh
  exact sub_pos.mp hh

theorem threshold18_W_strict {j : ℕ} (hj : 0 < j) : StrictAnti (threshold18W j) :=
  threshold18_strict hj 0 0

end Selection
