import NearExtrema
import LocalCutArea

/-! A fixed order needs only the contact inequality at that order.
This version holds for all positive displacements, without restricting
the score at the other end by a price of a label. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ}

theorem NearExtremaRange.bounds (hs : PriceSolution α h p v) (ha : 1 < α)
    (hr : NearExtremaRange α (positiveSupport p).card) :
    α ≤ 1+1/250 ∧
      ((α-1)*(gaussianM p v 0)^2 ≤ 1/250 ∨
        (α-1)*(1+((positiveSupport p).card : ℝ)/3)^2 ≤ 1/10) := by
  rcases hr with hu|⟨hb,hu⟩|⟨hb,hu⟩
  · have hn : (1:ℝ) ≤ (positiveSupport p).card := by
      exact_mod_cast (show 1 ≤ (positiveSupport p).card from support_pos hs.law)
    have hl := log_nonneg (show 1 ≤ 2*((positiveSupport p).card:ℝ) by linarith)
    exact ⟨by linarith only [hu,ha,mul_nonneg (sub_pos.mpr ha).le hl],
      Or.inl ((mul_le_mul_of_nonneg_left hs.near_endpoint (sub_pos.mpr ha).le).trans hu)⟩
  · exact ⟨hb,Or.inr hu⟩
  have hl : ((positiveSupport p).card : ℝ) ≤ 12 := by exact_mod_cast hu
  have h' := pow_le_pow_left₀ (by positivity)
    (show 1+((positiveSupport p).card : ℝ)/3 ≤ 5 by linarith only [hl]) 2
  exact ⟨hb,Or.inr ((mul_le_mul (show α-1 ≤ 1/250 by linarith only [hb]) h'
    (sq_nonneg _) (by norm_num)).trans (by norm_num))⟩

theorem PriceSolution.near_no_contact (hs : PriceSolution α h p v) (ha : 1 < α)
    (hr : NearExtremaRange α (positiveSupport p).card)
    {t : ℝ} (ht : 0 < t) (hc : deriv (gaussianM p v) t = (α-1)*(gaussianM p v t)^2)
    (hg : log (1+(α-1)*t*gaussianM p v t)/(α-1) ≤ logGap (gaussianJ p v) t) : False := by
  obtain ⟨hb,hu⟩ := NearExtremaRange.bounds hs ha hr
  have hlow := (hs.near_curvature ht.le).trans_eq hc
  have hpos := sub_pos.mpr ha
  have hm := gaussianM_pos hs.law v t
  have hmt : 5 ≤ gaussianM p v t := by
    by_contra! h
    have hsq : (gaussianM p v t)^2 < 25 := by nlinarith only [hm,h]
    linarith only [hlow,hsq,mul_le_mul_of_nonneg_right
      (show α-1 ≤ 1/250 by linarith only [hb]) (sq_nonneg (gaussianM p v t))]
  obtain ⟨_,_,_,hv⟩ := hs.price
  have hv' := fun i (hi : 0 < p i) => (hv i hi).1
  have hf := hc.symm.trans_lt (gaussianM_deriv_lt_one hs.law v t)
  have hx : 5/4 < gaussianM p v t - t := by
    by_contra! hy
    exact (not_lt_of_ge hg) ((gaussian_long_gap hs.law hv' hs.top t hmt hy).trans
      (long_contact_conflict ht hm hpos hf))
  rcases hu with hu|hu
  · have hw := localCut_deficit (C := 1) ht (logGap_zero _ (gaussianJ_pos hs.law v _))
      (gaussianLogGap_deriv hs.law v) (fun s => ((gaussianM_smooth hs.law v).1 s).hasDerivAt)
      (fun s _ => ⟨gaussianM_deriv_pos hs.law v s,gaussianM_deriv_lt_one hs.law v s⟩)
    have htm : t < gaussianM p v t := by linarith only [hx]
    have hlog := near_log_contact hpos hm ht htm hf
    have he : gaussianM p v t < 5 * gaussianM p v 0 := by
      by_contra! h
      have hs' := pow_le_pow_left₀ (show 0 ≤ 4/5 * gaussianM p v t by positivity)
        (show 4/5 * gaussianM p v t ≤ gaussianM p v t - gaussianM p v 0 by linarith only [h]) 2
      linarith only [hs',hw,hlog,hg,mul_lt_mul_of_pos_right htm hm,sq_nonneg (gaussianM p v t)]
    have hsq := pow_lt_pow_left₀ he hm.le (by decide : 2 ≠ (0:ℕ))
    linarith only [hlow,hu,mul_lt_mul_of_pos_left hsq hpos]
  have h := near_card_score hs.law hv' hmt hx.le
  have hsq := pow_lt_pow_left₀ h hm.le (by decide : 2 ≠ (0:ℕ))
  exact (not_lt_of_ge (hu.trans hlow)) (mul_lt_mul_of_pos_left hsq hpos)

theorem PriceSolution.near_critical (hs : PriceSolution α h p v) (ha : 1 < α)
    (hr : NearExtremaRange α (positiveSupport p).card)
    (t : ℝ) (ht : 0 < t)
    (he : secantNumerator (logGap (gaussianJ p v)) (gaussianM p v) (α-1) t = 0) :
    deriv (gaussianM p v) t < (α-1)*(gaussianM p v t)^2 := by
  obtain ⟨hm,hc⟩ := gaussianM_smooth hs.law v
  exact secant_contact_reduction (sub_pos.mpr ha) (logGap_zero _ (gaussianJ_pos hs.law v _))
    (fun s _ => gaussianLogGap_deriv hs.law v s) (fun s _ => (hm s).hasDerivAt)
    (fun s _ => (hc s).hasDerivAt) (fun s _ => gaussianM_pos hs.law v s)
    (fun _ hu hv hg => (hs.near_no_contact ha hr hu hv hg).elim) ht he

theorem PriceSolution.near_above (hs : PriceSolution α h p v) (ha : 1 < α)
    (hr : NearExtremaRange α (positiveSupport p).card) {x : ℝ} (hx : 0 < x)
    (he : 0 ≤ secantNumerator (logGap (gaussianJ p v)) (gaussianM p v) (α-1) x) :
    (α-1)*gaussianM p v 0 < gapSecant (logGap (gaussianJ p v)) (α-1) x := by
  let k := logGap (gaussianJ p v)
  let m := gaussianM p v
  let β := α-1
  have hb : 0 < β := sub_pos.mpr ha
  have hk (t) : HasDerivAt k (m t) t := gaussianLogGap_deriv hs.law v t
  have hm (t) : HasDerivAt m (deriv m t) t := ((gaussianM_smooth hs.law v).1 t).hasDerivAt
  have hzero : k 0 = 0 := logGap_zero _ (gaussianJ_pos hs.law v _)
  have ht : Tendsto (gapSecant k β) (𝓝[>] 0) (𝓝 (β*m 0)) := by
    have hd := ((hk 0).const_mul (-β)).exp.const_sub 1
    unfold gapSecant
    simpa only [hzero,mul_zero,exp_zero,one_mul,sub_self,sub_zero,zero_add,
      neg_mul,neg_neg,smul_eq_mul,inv_mul_eq_div] using hd.tendsto_slope_zero_right
  have hi : StrictMonoOn (gapSecant k β) (Ioc 0 x) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    · intro z hz
      exact (gapSecant_hasDeriv (hk z) β hz.1).continuousAt.continuousWithinAt
    rw [interior_Ioc]
    intro z hz
    rw [(gapSecant_hasDeriv (hk z) β hz.1).deriv]
    apply div_pos _ (sq_pos_of_pos hz.1)
    by_contra! hn
    apply (not_lt_of_ge he)
    apply neg_crossing_strict hz.2
      (fun u _ => (secantNumerator_hasDeriv (hk u) (hm u) β).continuousAt.continuousWithinAt) hn
    intro u hu hu'
    rw [(secantNumerator_hasDeriv (hk u) (hm u) β).deriv]
    have hup := hz.1.trans_le hu.1
    exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr (hs.near_critical ha hr u hup hu'))
  obtain ⟨y,hy,hyx⟩ := exists_between hx
  have hym : y ∈ Ioc (0 : ℝ) x := ⟨hy,hyx.le⟩
  refine lt_of_le_of_lt (le_of_tendsto ht ?_) (hi hym (right_mem_Ioc.mpr hx) hyx)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hy)]
    with t ht hlt
  exact (hi ⟨ht,(lt_trans hlt hyx).le⟩ hym hlt).le

end Selection
