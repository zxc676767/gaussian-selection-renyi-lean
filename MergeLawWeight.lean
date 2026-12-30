import Mathlib.MeasureTheory.Integral.SetIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! A single crossing and a nonnegative total integral suffice even after
truncation and multiplication by any monotone positive CDF. -/
noncomputable section
open Set MeasureTheory Filter
namespace MergeLaw

theorem tail_pos {a b : ℝ} {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi a))
    (hn : ∀ t, a < t → 0 ≤ f t) (hab : a < b) (hp : ∀ t ∈ Ioo a b, 0 < f t) :
    0 < ∫ t in Ioi a, f t := by
  have he : 0 ≤ᵐ[volume.restrict (Ioi a)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hn t ht
  apply (integral_pos_iff_support_of_nonneg_ae he hf).mpr
  have hs : Ioo a b ⊆ Function.support f := fun t ht => (hp t ht).ne'
  apply lt_of_lt_of_le _ (measure_mono hs)
  rw [Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr
    (show Ioo a b ⊆ Ioi a from fun _ h => h.1),Real.volume_Ioo]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

theorem weighted_crossing {D W : ℝ → ℝ} {z : ℝ} {P : Prop} (hz : 0 ≤ z)
    (hw : Monotone W) (hw0 : ∀ t, 0 ≤ W t) (hw1 : ∀ t, W t ≤ 1)
    (hwp : ∀ t, 0 < t → 0 < W t) (hd : IntegrableOn D (Ioi 0))
    (hm : 0 ≤ ∫ t in Ioi 0, D t)
    (hcross : ∀ x y, 0 < x → x < y → 0 ≤ D x → 0 ≤ D y ∧ (P → 0 < D y)) :
    (0 ≤ ∫ t in Ioi z, W t * D t) ∧ (P → 0 < z → 0 < ∫ t in Ioi z, W t * D t) := by
  have hwD : IntegrableOn (fun t => W t * D t) (Ioi z) := by
    apply (hd.mono_set (Ioi_subset_Ioi hz)).bdd_mul hw.measurable.aestronglyMeasurable
    exact ⟨1, fun t => by rw [Real.norm_eq_abs,abs_of_nonneg (hw0 t)]; exact hw1 t⟩
  by_cases h : 0 < z ∧ 0 ≤ D z
  · have hn : ∀ t, z < t → 0 ≤ W t * D t :=
      fun t ht => mul_nonneg (hw0 t) (hcross z t h.1 ht h.2).1
    refine ⟨setIntegral_nonneg measurableSet_Ioi hn, fun hP _ => ?_⟩
    apply tail_pos hwD hn (lt_add_one z)
    exact fun t ht => mul_pos (hwp t (h.1.trans ht.1)) ((hcross z t h.1 ht.1 h.2).2 hP)
  let S := insert (0 : ℝ) (W '' {t | 0 < t ∧ D t < 0})
  let A := sSup S
  have hb : BddAbove S := by
    refine ⟨1, ?_⟩
    rintro a (rfl|⟨u,_,rfl⟩)
    · exact zero_le_one
    exact hw1 u
  have hA : 0 ≤ A := le_csSup hb (mem_insert _ _)
  have hneg (t : ℝ) (ht : 0 < t) (hdt : D t < 0) : W t ≤ A :=
    le_csSup hb (mem_insert_of_mem _ ⟨t,⟨ht,hdt⟩,rfl⟩)
  have hord (t u : ℝ) (ht : 0 < t) (hdt : 0 ≤ D t) (hdu : D u < 0) : u < t := by
    by_contra! htu
    rcases htu.eq_or_lt with rfl|hlt
    · exact hdu.not_le hdt
    exact hdu.not_le (hcross t u ht hlt hdt).1
  let H := (Ioi z).indicator (fun t => W t * D t)
  have hH : IntegrableOn H (Ioi 0) := by
    apply Integrable.indicator _ measurableSet_Ioi
    apply Integrable.bdd_mul hd hw.measurable.aestronglyMeasurable
    exact ⟨1, fun t => by rw [Real.norm_eq_abs,abs_of_nonneg (hw0 t)]; exact hw1 t⟩
  have hdiff (t : ℝ) (ht : 0 < t) : 0 ≤ H t - A * D t := by
    apply sub_nonneg.mpr
    rcases lt_or_ge (D t) 0 with ht'|ht'
    · by_cases htz : t ∈ Ioi z
      · rw [show H t = W t*D t from indicator_of_mem htz _]
        exact mul_le_mul_of_nonpos_right (hneg t ht ht') ht'.le
      rw [show H t = 0 from indicator_of_not_mem htz _]
      exact mul_nonpos_of_nonneg_of_nonpos hA ht'.le
    have htz : z < t := by
      rcases hz.eq_or_lt with rfl|hz'
      · exact ht
      exact hord t z ht ht' (lt_of_not_ge (fun hdz => h ⟨hz',hdz⟩))
    rw [show H t = W t*D t from indicator_of_mem (mem_Ioi.mpr htz) _]
    apply mul_le_mul_of_nonneg_right _ ht'
    apply csSup_le ⟨0,mem_insert _ _⟩
    rintro a (rfl|⟨u,hu,rfl⟩)
    · exact hw0 t
    exact hw (hord t u ht ht' hu.2).le
  have hid : IntegrableOn (fun t => H t - A * D t) (Ioi 0) :=
    hH.sub (hd.const_mul A)
  have he : (∫ t in Ioi 0, H t - A * D t) =
      (∫ t in Ioi z, W t * D t) - A * ∫ t in Ioi 0, D t := by
    rw [integral_sub hH (hd.const_mul A),integral_mul_left]
    unfold H
    rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi hz)]
  have h0 := mul_nonneg hA hm
  constructor
  · apply h0.trans
    apply sub_nonneg.mp
    rw [← he]
    exact setIntegral_nonneg measurableSet_Ioi hdiff
  intro _ hz'
  have hdz := lt_of_not_ge (fun hdz => h ⟨hz',hdz⟩)
  have ha := (hwp z hz').trans_le (hneg z hz' hdz)
  apply h0.trans_lt
  apply sub_pos.mp
  rw [← he]
  apply tail_pos hid hdiff hz'
  intro t ht
  have ht' : D t < 0 := by
    by_contra! hdt
    exact ht.2.asymm (hord t z ht.1 hdt hdz)
  rw [show H t = 0 from indicator_of_not_mem (not_lt.mpr ht.2.le) _]
  exact sub_pos.mpr (mul_neg_of_pos_of_neg ha ht')

end MergeLaw
