import Quad10Dom

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem quad10_trim {f : ℝ → ℝ} (h : Quad10Fit f) {x : ℝ} (hx : 0 ≤ x)
    {a : ℝ} {S : Set ℝ} (hs : MeasurableSet S)
    (he : S ∩ Ioc (-12:ℝ) 12 = Ioc a 12) :
    |arc10I x S f - ∫ t in Ioc a 12, arc10W x t*f t| ≤ 2/10^19 := by
  let g := fun t => arc10W x t*f t
  let T := Ioc (-12:ℝ) 12
  let L := (Iic (-12:ℝ)).indicator quad10Major
  let R := (Ioi (12:ℝ)).indicator quad10Major
  have ht : MeasurableSet T := measurableSet_Ioc
  have hg := quad10_int h hx
  have hl : Integrable L := quad10_major_int.indicator measurableSet_Iic
  have hr : Integrable R := quad10_major_int.indicator measurableSet_Ioi
  have hp (t : ℝ) : |S.indicator g t - (S ∩ T).indicator g t| ≤ L t + R t := by
    have hn (u : ℝ) : 0 ≤ quad10Major u :=
      mul_nonneg (by norm_num) (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (pow_nonneg (abs_nonneg _) _))
    have hl' : 0 ≤ L t := indicator_nonneg (fun u _ => hn u) _
    have hr' : 0 ≤ R t := indicator_nonneg (fun u _ => hn u) _
    by_cases hu : t ∈ S
    · rw [indicator_of_mem hu]
      by_cases hv : t ∈ T
      · rw [indicator_of_mem (show t ∈ S ∩ T from ⟨hu,hv⟩),sub_self,abs_zero]
        exact add_nonneg hl' hr'
      rw [indicator_of_not_mem (show t ∉ S ∩ T from fun h => hv h.2),sub_zero]
      rcases le_or_gt t (-12) with hw|hw
      · unfold L
        rw [indicator_of_mem (mem_Iic.mpr hw)]
        exact (quad10_dom h hx (by linarith only [hw,neg_le_abs t] : 12 ≤ |t|)).trans
          (le_add_of_nonneg_right hr')
      have he' : 12 < t := lt_of_not_ge fun h => hv ⟨hw,h⟩
      unfold R
      rw [indicator_of_mem (mem_Ioi.mpr he')]
      exact (quad10_dom h hx (he'.le.trans (le_abs_self t))).trans (le_add_of_nonneg_left hl')
    rw [indicator_of_not_mem hu,indicator_of_not_mem (show t ∉ S ∩ T from fun h => hu h.1),
      sub_self,abs_zero]
    exact add_nonneg hl' hr'
  have hv := (abs_integral_le_integral_abs (f := fun t => S.indicator g t-(S ∩ T).indicator g t)).trans
    (integral_mono (((hg.indicator hs).sub' (hg.indicator (hs.inter ht))).abs)
      (hl.add'' hr) hp)
  rw [integral_sub (hg.indicator hs) (hg.indicator (hs.inter ht)),integral_add hl hr] at hv
  unfold L R at hv
  rw [integral_indicator (hs.inter ht),integral_indicator measurableSet_Iic,
    integral_indicator measurableSet_Ioi,show S ∩ T = Ioc a 12 from he] at hv
  exact hv.trans (by linarith only [quad10_tail,quad10_left])

end Selection
