import Gap9Floor
import EdgeRate
import CompactFinish

/-! An absolute bound on support size for every four-level stationary
solution, uniform over all orders greater than one. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection


theorem gap9_level_bound {x k β : ℝ} (hx : 0 < x) (hu : x ≤ 17)
    (hb : 1/70 ≤ β) (hk : 9/8*x ≤ k) (hs : x^2 ≤ 4*k) :
    1/67 ≤ (1-exp (-β*k))/x := by
  have h0 : 0 ≤ k := by linarith only [hx,hk]
  have hx' : 0 ≤ 67-x := by linarith only [hu]
  have he : 70*x ≤ k*(67-x) := by
    rcases le_total x 4.5 with h|h
    · have h1 : 62.5 ≤ 67-x := by linarith only [h]
      linarith only [mul_le_mul hk h1 (by norm_num) h0,hx]
    have hh : 280 ≤ x*(67-x) := by
      linarith only [mul_nonneg (sub_nonneg.mpr h)
        (show 0 ≤ 62.5-x by linarith only [hu])]
    linear_combination (1/4)*mul_le_mul_of_nonneg_right hs hx' +
      (1/4)*mul_le_mul_of_nonneg_left hh hx.le
  have h1 : x ≤ β*k*(67-x) := by
    linear_combination (1/70)*he + mul_le_mul_of_nonneg_right hb (mul_nonneg h0 hx')
  have h2 := mul_le_mul_of_nonneg_left (add_one_le_exp (β*k)) hx'
  rw [le_div_iff₀ hx,neg_mul,exp_neg]
  apply le_of_mul_le_mul_right _ (exp_pos (β*k))
  rw [sub_mul,one_mul,inv_mul_cancel₀ (exp_pos _).ne']
  linear_combination (1/67)*h1 + (1/67)*h2

variable {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ}

theorem gap9_four_labels (h4 : 3 < (positiveMasses p).card) :
    ∃ i j k l, 0 < p k ∧ p k < p j ∧ p j < p i ∧ p i < p l := by
  let N := (positiveMasses p).card
  have hN : 3 < N := h4
  let f := (positiveMasses p).orderIsoOfFin (show (positiveMasses p).card = N by rfl)
  let a : Fin N := ⟨0,by omega⟩
  let b : Fin N := ⟨1,by omega⟩
  let c : Fin N := ⟨2,by omega⟩
  let d : Fin N := ⟨3,hN⟩
  obtain ⟨k,hk,ek⟩ := mem_positiveMasses.mp (f a).2
  obtain ⟨j,_,ej⟩ := mem_positiveMasses.mp (f b).2
  obtain ⟨i,_,ei⟩ := mem_positiveMasses.mp (f c).2
  obtain ⟨l,_,el⟩ := mem_positiveMasses.mp (f d).2
  refine ⟨i,j,k,l,hk,?_,?_,?_⟩
  · rw [ek,ej]
    exact f.strictMono (show a < b from Nat.zero_lt_one)
  · rw [ej,ei]
    exact f.strictMono (show b < c from (by decide : (1:ℕ) < 2))
  rw [ei,el]
  exact f.strictMono (show c < d from (by decide : (2:ℕ) < 3))

theorem PriceSolution.gap9_multiplier (hs : PriceSolution α h p v) (ha : 1 < α)
    (h4 : 3 < (positiveMasses p).card) {T η : ℝ}
    (hf : AffinePricing (gaussianJ p v) p v (α-1) T η) :
    T * (gaussianJ p v 0)^(α-1) ≤ 67 := by
  have hb : 1/70 ≤ α-1 := by
    by_contra! hn
    exact not_lt_of_ge (hs.gap9_three ha (Or.inl hn.le)) h4
  obtain ⟨i,j,k,l,hk,hkj,hji,hil⟩ := gap9_four_labels h4
  have hi := (hk.trans hkj).trans hji
  have hP := hil.trans_le (hf.stationary l (hi.trans hil)).2.1
  have hx := priceGap_pos hf.order hf.mult hi hP
  rw [hf.price_diff hi] at hx
  have hc := hs.triple_score_cut ha hk hkj hji
  have hm : gaussianM p v (-v i) ≤ 8.5 := by
    by_contra! hm
    have h2 := pow_le_pow_left₀ (show (0:ℝ) ≤ 8.5 by norm_num) hm.le 2
    have h3 := mul_le_mul hb h2 (by norm_num) hf.order.le
    linarith only [h3,hc,show (0:ℝ) ≤ 1/((positiveSupport p).card:ℝ) by positivity]
  have hx' : -v i ≤ 17 := by linarith only [hs.half_gap (-v i),hm]
  obtain ⟨a,ha',ha0⟩ := hs.top
  let K := logGap (gaussianJ p v)
  have h1 : 9/8*(-v i) ≤ K (-v i) :=
    (edge_rate hs (mem_positiveSupport.mpr ha') (mem_positiveSupport.mpr hi)
      ha0 (neg_neg _).symm hx rfl).1
  have h2 : (-v i)^2 ≤ 4*K (-v i) := by
    have hd (t : ℝ) : HasDerivAt (fun z => K z-z^2/4) (gaussianM p v t-t/2) t := by
      convert (gaussianLogGap_deriv hs.law v t).sub
        (((hasDerivAt_id' t).pow 2).div_const 4) using 1
      norm_num
      ring
    have hmo := monotone_of_deriv_nonneg (f := fun z => K z-z^2/4)
      (fun t => (hd t).differentiableAt) (fun t => by
        rw [(hd t).deriv];exact sub_nonneg.mpr (hs.half_gap t))
    have hzero : K 0 = 0 := logGap_zero _ (gaussianJ_pos hs.law v _)
    have hr : K 0-0^2/4 ≤ K (-v i)-(-v i)^2/4 := hmo hx.le
    linarith only [hr,hzero]
  have hsec := (hf.stationary i hi).secant hf.order hf.mult hP
  rw [hf.price_diff hi] at hsec
  have h3 := (gap9_level_bound hx hx' hb h1 h2).trans_eq hsec
  have hpos := mul_pos hf.mult (rpow_pos_of_pos (hf.pos 0) (α-1))
  rw [div_le_div_iff₀ (by norm_num) hpos] at h3
  linarith only [h3]

theorem PriceSolution.gap9_span (hs : PriceSolution α h p v) (ha : 1 < α)
    (h4 : 3 < (positiveMasses p).card) (q : Fin n) (hq : 0 < p q) :
    -67 ≤ v q := by
  obtain ⟨T,η,hf⟩ := hs.affine ha
  have h3 := hs.gap9_multiplier ha h4 hf
  have hd := hf.price_diff hq
  unfold priceGap at hd
  linarith only [hd,h3,mul_pos hf.mult (rpow_pos_of_pos hq (α-1))]

theorem PriceSolution.gap9_log_mass (hs : PriceSolution α h p v) (ha : 1 < α)
    (h4 : 3 < (positiveMasses p).card) (q : Fin n) (hq : 0 < p q) :
    -2525 < log (p q) := by
  obtain ⟨_,_,_,hv⟩ := hs.price
  have hu := (hs.gap9_compact ha h4).1
  have h0 := gap8_mass_from_score hs.law (fun i hi => (hv i hi).1) hu
  let x := -v q
  let K := logGap (gaussianJ p v)
  let M := gaussianM p v
  have hx : 0 ≤ x := neg_nonneg.mpr (hv q hq).1
  have hx' : x ≤ 67 := by unfold x;linarith only [hs.gap9_span ha h4 q hq]
  have hz : K 0 = 0 := logGap_zero _ (gaussianJ_pos hs.law v 0)
  have hd (t : ℝ) : HasDerivAt (fun z => K z-z^2/2) (M t-t) t := by
    convert (gaussianLogGap_deriv hs.law v t).sub (((hasDerivAt_id' t).pow 2).div_const 2) using 1
    norm_num [M]
  have hh : K x ≤ 4*x+x^2/2 := by
    rcases hx.eq_or_lt with h|h
    · rw [← h,hz]
      norm_num
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope _ _ h
      (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
    rw [hz] at he
    norm_num at he
    have hm : M t-t ≤ M 0-0 := (gaussianM_difference hs.law v).antitone ht.1.le
    rw [he,div_le_iff₀ h] at hm
    have hu' : M 0 ≤ 4 := hu.le
    linear_combination hm + mul_le_mul_of_nonneg_right hu' hx
  have hk : K x = log (gaussianJ p v 0)-log (p q) := by
    unfold K x
    rw [logGap,neg_neg,← hs.mass q hq,log_div (gaussianJ_pos hs.law v 0).ne' hq.ne']
  have hslack : (0:ℝ) ≤ 1 := zero_le_one
  linear_combination hh - hk + 4*hx' + (1/2)*pow_le_pow_left₀ hx hx' 2 + h0 +
    gap9_threshold_four + (1/2)*hslack

theorem PriceSolution.gap9_card (hs : PriceSolution α h p v) (ha : 1 < α)
    (h4 : 3 < (positiveMasses p).card) : ((positiveSupport p).card:ℝ) < exp 2525 := by
  have hi : (∑ _ ∈ positiveSupport p, exp (-2525)) < ∑ i ∈ positiveSupport p, p i := by
    apply Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (support_pos hs.law))
    intro i hi
    have hp := mem_positiveSupport.mp hi
    exact (lt_log_iff_exp_lt hp).mp (hs.gap9_log_mass ha h4 i hp)
  rw [Finset.sum_const,nsmul_eq_mul,exp_neg,← div_eq_mul_inv,sum_positiveSupport hs.law,
    div_lt_iff₀ (exp_pos _),one_mul] at hi
  exact hi

theorem PriceSolution.gap9_reduction (hs : PriceSolution α h p v) (ha : 1 < α)
    (h4 : 3 < (positiveMasses p).card) :
    1/70 < α-1 ∧ α-1 < 7/17 ∧ h < 852 ∧ gaussianM p v 0 < 4 ∧
    ((positiveSupport p).card:ℝ) < exp 2525 ∧
    ∀ i, 0 < p i → exp (-2525) < p i ∧ -67 ≤ v i ∧ v i ≤ 0 := by
  have hb : 1/70 < α-1 := by
    by_contra! hn
    exact not_lt_of_ge (hs.gap9_three ha (Or.inl hn)) h4
  have hu := (hs.gap9_compact ha h4).1
  have hh : h < 852 := by
    by_contra! ht
    apply not_lt_of_ge (hs.gap8_entropy_score ha (r := 4) ?_) hu
    linarith only [hb,mul_le_mul_of_nonneg_left gap9_threshold_four (zero_lt_one.trans ha).le,
      mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr ha.le)]
  obtain ⟨_,_,_,hv⟩ := hs.price
  refine ⟨hb,(hs.four_cut ha h4).1,hh,hu,hs.gap9_card ha h4,?_⟩
  exact fun i hi => ⟨(lt_log_iff_exp_lt hi).mp (hs.gap9_log_mass ha h4 i hi),
    hs.gap9_span ha h4 i hi,(hv i hi).1⟩

theorem gaussian_gap9_support_three [NeZero n] (ha : 1 < α) (hp : Law p)
    (he : entropy α p = h) (hn : exp 2525 ≤ ((positiveSupport p).card:ℝ))
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p ∨
      IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (positiveMasses p).card ≤ 3 := by
  by_contra! h4
  have hsol : ∃ v, PriceSolution α h p v := by
    rcases hm with hm|hm
    · exact min_solution ha hp he hm
    rcases ((entropy_nonneg hp ha).trans_eq he).eq_or_lt with h0|hh0
    · have hc := near_entropy_endpoint ha hp he (Or.inl h0.symm)
      omega
    rcases (he.symm.trans_le (entropy_le_log hp ha)).eq_or_lt with hu|hu
    · have hc := near_entropy_endpoint ha hp he (Or.inr hu)
      omega
    obtain ⟨v,hs,_⟩ := max_solution ha hh0 hu hp he hm
    exact ⟨v,hs⟩
  obtain ⟨v,hs⟩ := hsol
  exact not_lt_of_ge hn (hs.gap9_card ha h4)

end Selection

