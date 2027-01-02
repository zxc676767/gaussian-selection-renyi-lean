import Run18ShannonTail
import Run18BinaryGap

/-! The ratio of binary entropy to the smaller mass differs from its
self-information by a number between zero and one. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


def shannon18S (x : ℝ) := bin18H (shannon18P x)/shannon18P x

theorem shannon18_pos (x : ℝ) : 0 < shannon18P x := gaussianPhi_pos _

theorem shannon18_lt (x : ℝ) : shannon18P x < 1 := gaussianPhi_lt_one _

theorem shannon18_rest {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    -(u*log u) ≤ bin18H u ∧ bin18H u ≤ -(u*log u) + u := by
  have hv := sub_pos.mpr hu.2
  have hneg := Real.log_nonpos hv.le (sub_le_self _ hu.1.le)
  have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hv)) hv.le
  rw [Real.log_inv,mul_sub,mul_inv_cancel₀ hv.ne',mul_one] at h
  unfold bin18H
  exact ⟨(le_sub_self_iff _).mpr (mul_nonpos_of_nonneg_of_nonpos hv.le hneg),by linarith only [h]⟩

theorem shannon18_compare (x : ℝ) :
    shannon18L x ≤ shannon18S x ∧ shannon18S x ≤ shannon18L x + 1 := by
  have hu := shannon18_pos x
  obtain ⟨h,h'⟩ := shannon18_rest ⟨hu,shannon18_lt x⟩
  unfold shannon18S shannon18L
  rw [le_div_iff₀ hu,div_le_iff₀ hu]
  constructor <;> linarith only [h,h']

theorem shannon18_spos (x : ℝ) : 0 < shannon18S x :=
  lt_of_lt_of_le (neg_pos.mpr (Real.log_neg (shannon18_pos x) (shannon18_lt x)))
    (shannon18_compare x).1

end Selection
