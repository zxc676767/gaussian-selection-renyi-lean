import Run18ScanNecessary
import Run18BarrierLimit

/-! A second term on the sufficient side. We work with the critical
order itself and keep the dependence on its increment explicit. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


def scan18R (b : ℝ) := 1-b*log b + b*(poly18Constant+4.5*b)

theorem scan18_r : Continuous scan18R := by
  unfold scan18R
  exact (continuous_const.sub continuous_mul_log).add
    (continuous_id.mul (continuous_const.add (continuous_const.mul continuous_id)))

theorem scan18_linear {b k : ℝ} (hb : 0 < b)
    (hu : k^2 ≤ 2*(poly18Main b + 4.5*b)) :
    k*b ≤ √π/2 + b*(2/√π)*scan18R b := by
  have he : 2*(poly18Main b+4.5*b)*b^2 = π/4 + 2*b*scan18R b := by
    unfold poly18Main scan18R
    field_simp
    ring
  have hq : (k*b)^2 ≤ π/4 + 2*b*scan18R b := by
    rw [mul_pow,← he]
    exact mul_le_mul_of_nonneg_right hu (sq_nonneg _)
  have hp : 0 < √π := by positivity
  have hd := sq_sqrt pi_pos.le
  apply le_of_mul_le_mul_left _ hp
  have ht : √π*(√π/2+b*(2/√π)*scan18R b) = π/2+2*b*scan18R b := by
    rw [mul_add]
    congr 1
    · nlinarith only [hd]
    field_simp
    exact Or.inl (mul_comm b 2)
  rw [ht]
  nlinarith only [sq_nonneg (k*b-√π/2),hq,hd]

theorem scan18_upper {n : ℕ} [NeZero n] (hn : 4 ≤ n) :
    barrier18K n*(ray18Tau n-1) ≤ √π/2 +
      (ray18Tau n-1)*(2/√π)*scan18R (ray18Tau n-1) := by
  apply scan18_linear (sub_pos.mpr (ray18_positive (by omega)))
  rw [barrier18_K_sq (by omega)]
  exact mul_le_mul_of_nonneg_left (scan18_necessary hn) (by norm_num)

end Selection
