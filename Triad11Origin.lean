import Triad11Tube
import Triad11Samples

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open MeasureTheory

theorem triad11_E_diff (t : ℝ) : DifferentiableAt ℝ sharp10E t :=
  (triad11_fifth (nearUniform_law (by decide : 0 < 3)) 0 t).2.differentiableAt

theorem triad11_E_shift {t : ℝ} (ht : t ∈ Icc (0:ℝ) 0.00033) :
    |deriv sharp10E t-deriv sharp10E 0| ≤ 0.0198 := by
  have hp := nearUniform_law (by decide : 0 < 3)
  have hs : (positiveSupport (nearUniform 3)).card = 3 := by
    have he : positiveSupport (nearUniform 3) = Finset.univ := by
      ext i
      norm_num [mem_positiveSupport,nearUniform]
    rw [he]
    simp
  have h : sharp10E = triad11J4 (gaussianJ (nearUniform 3) 0) := rfl
  have hm : |(∫ x, -deriv sharp10G (supportMax hp 0 x-t) ∂gaussianSpace 3) -
      (∫ x, -deriv sharp10G (supportMax hp 0 x-0) ∂gaussianSpace 3)| ≤ 60*0.00033 := by
    have hk := triad11_major hs
    have hd : 0 ≤ (0.00033:ℝ) := by norm_num
    rw [← integral_sub (triad11_fifth hp 0 t).1 (triad11_fifth hp 0 0).1]
    apply abs_integral_le_integral_abs.trans
    rw [← hk.2,← integral_mul_right]
    apply integral_mono ((triad11_fifth hp 0 t).1.sub' (triad11_fifth hp 0 0).1).abs
      (hk.1.mul_const 0.00033)
    intro x
    dsimp only
    rw [sub_zero]
    have hz : |supportMax hp 0 x-t-supportMax hp 0 x| ≤ 0.00033 := by
      rw [abs_le]
      constructor <;> linarith only [ht.1,ht.2]
    exact (triad11_growth5.step hz (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (triad11_major_max hp x) hd)
  rw [h,(triad11_fifth hp 0 t).2.deriv,(triad11_fifth hp 0 0).2.deriv]
  exact hm.trans_eq (by norm_num)

theorem triad11_E_initial :
    sharp10E 0 ∈ Icc (-0.0061:ℝ) (-0.0058) ∧
    deriv sharp10E 0 ∈ Icc (-0.143:ℝ) (-0.098) := by
  obtain ⟨a,b,ha,hb,⟨u,hu,eu⟩,⟨v,hv,ev⟩⟩ := triad11_interpolation triad11_E_diff
  have hh := abs_le.mp (triad11_E_shift (Ioo_subset_Icc_self hv))
  have h0 : deriv sharp10E 0 ∈ Icc (-0.143:ℝ) (-0.098) := by
    constructor <;> linarith only [hh.1,hh.2,hb.1,hb.2,ev]
  refine ⟨?_,h0⟩
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope sharp10E (deriv sharp10E) hu.1
    (fun t _ => (triad11_E_diff t).continuousAt.continuousWithinAt)
    (fun t _ => (triad11_E_diff t).hasDerivAt)
  have ht' := abs_le.mp (triad11_E_shift (show t ∈ Icc 0 0.00033 from
    ⟨ht.1.le,by linarith only [ht.2,hu.2]⟩))
  rw [sub_zero,eq_div_iff hu.1.ne'] at he
  have h1 : -0.17 ≤ deriv sharp10E t := by linarith only [ht'.1,h0.1]
  have h2 : deriv sharp10E t ≤ 0 := by linarith only [ht'.2,h0.2]
  constructor <;> linarith only [he,eu,ha.1,ha.2,hu.1,hu.2,
    mul_le_mul_of_nonneg_right h1 hu.1.le,mul_le_mul_of_nonneg_right h2 hu.1.le,
    mul_le_mul_of_nonneg_right hb.1 hu.1.le,mul_le_mul_of_nonneg_right hb.2 hu.1.le]

end Selection
