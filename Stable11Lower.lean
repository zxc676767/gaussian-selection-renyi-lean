import Stable11Uniform

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

variable {n : ℕ} [NeZero n] {T : ℝ}

def stable11Loss := ∫ x : ℝ, |x| ∂gaussianReal 0 1

omit [NeZero n] in
theorem stable11_loss (i : Fin n) :
    (∫ x, |x i| ∂gaussianSpace n) = stable11Loss := by
  rw [stable11Loss,← canonical_map n i]
  exact (integral_map (measurable_pi_apply i).aemeasurable
    (show Measurable (fun z : ℝ => |z|) from measurable_id.abs).aestronglyMeasurable).symm

theorem stable11_lower (n : ℕ) [NeZero n] (T : ℝ) :
    T*(1-gaussianPhi T ^ n)-stable11Loss ≤ gaussianWidth (nearUniform n) := by
  have hp := nearUniform_law (NeZero.pos n)
  let E := {x | supportMax hp 0 x < T}
  have hm : MeasurableSet E := measurableSet_lt (supportMax_meas hp 0) measurable_const
  have ht : Integrable (fun _ => T) (gaussianSpace n) := integrable_const T
  have hi := ht.indicator hm
  have hz := ((canonical_scores n).1 0).abs
  have hb : (∫ x, T - E.indicator (fun _ => T) x - |x 0| ∂gaussianSpace n) ≤
      ∫ x, supportMax hp 0 x ∂gaussianSpace n := by
    apply integral_mono ((ht.sub hi).sub hz) (supportMax_integrable hp 0)
    intro x
    change T - E.indicator (fun _ => T) x - |x 0| ≤ supportMax hp 0 x
    by_cases hx : x ∈ E
    · rw [Set.indicator_of_mem hx,sub_self,zero_sub]
      apply (neg_abs_le _).trans
      have h0 := mem_positiveSupport.mpr (nearUniform_pos (NeZero.pos n) 0)
      simpa only [supportMax,Pi.zero_apply,add_zero] using Finset.le_sup' (s := positiveSupport (nearUniform n))
        (fun j => x j + (0:Fin n → ℝ) j) h0
    rw [Set.indicator_of_not_mem hx,sub_zero]
    exact (sub_le_self T (abs_nonneg _)).trans (le_of_not_gt hx)
  have hs : positiveSupport (nearUniform n) = Finset.univ := by
    ext i
    exact iff_of_true (mem_positiveSupport.mpr (nearUniform_pos (NeZero.pos n) i))
      (Finset.mem_univ i)
  have he : (gaussianSpace n E).toReal = gaussianPhi T ^ n := by
    unfold E
    rw [supportMax_cdf]
    simp [gaussianK,hs]
  have hi' : Integrable (fun x => T - E.indicator (fun _ => T) x) (gaussianSpace n) := ht.sub hi
  rw [integral_sub hi' hz,integral_sub ht hi,
    integral_indicator_const T hm,smul_eq_mul,integral_const,measure_univ,show (1:ENNReal).toReal = 1 by simp,one_smul] at hb
  rw [stable11_uniform]
  change T - (gaussianSpace n E).toReal * T - (∫ x, |x 0| ∂gaussianSpace n) ≤ _ at hb
  rw [he,stable11_loss] at hb
  exact le_trans (le_of_eq (by ring)) hb

end Selection
