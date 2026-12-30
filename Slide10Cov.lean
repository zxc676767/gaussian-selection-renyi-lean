import Cap10Closed
import Slide10Kernel

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem slide10_cov {x : ℝ} {p f : ℝ → ℝ} (h : Cap10Law x p)
    (hf : Pg9 f) (ha : StrictAnti f) :
    0 < act9A (osc9Measure x p) (cap10M x p) f := by
  letI := h.prob
  let m := cap10M x p
  let a := millsX m
  have hl : millsL a = m := millsL_x h.pos
  let μ := osc9Measure x p
  have hi : Act9Finite μ := act9_finite h.offset h.mono h.bdd h.nn
  let g := fun t => m-millsL t
  have hg : Pg9 g := (Pg9.cn m).sub pg9_L
  have hz : (∫ t, g t ∂μ) = 0 := by
    unfold g
    rw [integral_sub (integrable_const m) (hi pg9_L),cap10_convert x h.mono h.nn millsL]
    simp [m,cap10M]
  let F := fun t => g t*(f t-f a)
  have hF : Pg9 F := hg.mul (hf.sub (Pg9.cn (f a)))
  have he : act9A μ m f = ∫ t, F t ∂μ := by
    simp only [F,mul_sub]
    rw [integral_sub (hi (hg.mul hf)) ((hi hg).mul_const (f a)),integral_mul_right,hz,
      zero_mul,sub_zero]
    rfl
  have hn (t : ℝ) : 0 ≤ F t := by
    rcases le_total t a with ht|ht
    · exact mul_nonneg (sub_nonneg.mpr ((millsL_strict.monotone ht).trans_eq hl))
        (sub_nonneg.mpr (ha.antitone ht))
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hl.symm.trans_le (millsL_strict.monotone ht)))
      (sub_nonpos.mpr (ha.antitone ht))
  rw [he]
  apply (integral_pos_iff_support_of_nonneg hn (hi hF)).mpr
  have hc := osc9_domain x h.mono
  obtain ⟨t,ht,ht'⟩ := hc.cofinal (a+1)
  have hu := (lt_add_one a).trans_le ht'
  have hp : 0 < F t := mul_pos_of_neg_of_neg
    (sub_neg.mpr (hl.symm.trans_lt (millsL_strict hu))) (sub_neg.mpr (ha hu))
  apply hc.positive t ht
  filter_upwards [hF.1.continuousAt.eventually (lt_mem_nhds hp)] with u h'
  exact ne_of_gt h'

end Selection
