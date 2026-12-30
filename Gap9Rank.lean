import Rank8Elementary
import Rank8Exceptions

/-! A sharper score cutoff at ordered price triples. -/
noncomputable section
open Real SharpGap Set Finset
namespace Selection
variable {n : ℕ} {p v : Fin n → ℝ} {α β h : ℝ} {i j k : Fin n}

def gap9Radius (β : ℝ) := √(3/β)

theorem gap9_tangent (x : ℝ) : 4.4*(x-0.5) < exp x := by
  have hu : 4.4 < exp 1.5 := by
    rw [show (1.5:ℝ) = 1+0.5 by norm_num,exp_add]
    have h : 1.625 ≤ exp 0.5 := by
      linarith only [quadratic_le_exp_of_nonneg (show 0 ≤ (0.5:ℝ) by norm_num)]
    exact lt_of_lt_of_le (show (4.4:ℝ) < 2.718*1.625 by norm_num)
      (mul_le_mul (by linarith only [exp_one_gt_d9]) h (by norm_num) (exp_pos _).le)
  have hh := mul_lt_mul_of_pos_right hu (exp_pos (x-1.5))
  rw [← exp_add,show 1.5+(x-1.5)=x by ring] at hh
  linarith only [hh,add_one_le_exp (x-1.5)]

theorem PriceSolution.gap9_area (hs : PriceSolution α h p v) (hi : 0 < p i)
    (hd : v j < v i) (h : gaussianM p v (-v j) ≤ v i-v j) :
    let d := v i-v j
    let S := gaussianM p v (-v j)
    d*secRate (gaussianJ p v) (v i) (v j) ≥ d^2/2-d*S+S^2 := by
  let K := logGap (gaussianJ p v)
  let M := gaussianM p v
  let a := -v i
  let b := -v j
  let z := a+2*((b-a)-M b)
  obtain ⟨_,_,_,hv⟩ := hs.price
  have ha : 0 ≤ a := neg_nonneg.mpr (hv i hi).1
  have hb : b/2 ≤ M b := hs.half_gap b
  have hh : M b ≤ b-a := by
    change M b ≤ v i-v j at h
    rw [show b-a = v i-v j by unfold b a; ring]
    exact h
  have haz : a ≤ z := by unfold z;linarith only [hh]
  have hzb : z ≤ b := by unfold z;linear_combination ha + 2*hb
  have h1 : (z-a)^2/4 ≤ K z-K a := by
    have he (t : ℝ) : HasDerivAt (fun u => K u-u^2/4) (M t-t/2) t := by
      convert (gaussianLogGap_deriv hs.law v t).sub (((hasDerivAt_id' t).pow 2).div_const 4) using 1
      norm_num [M]
      ring
    have hm := monotone_of_deriv_nonneg (f := fun u => K u-u^2/4)
      (fun t => (he t).differentiableAt) (fun t => by
        rw [(he t).deriv];exact sub_nonneg.mpr (hs.half_gap t))
    have ht : K a-a^2/4 ≤ K z-z^2/4 := hm haz
    linear_combination ht + (1/2)*mul_nonneg ha (sub_nonneg.mpr haz)
  have h2 : M b*(b-z)-(b-z)^2/2 ≤ K b-K z := by
    rcases hzb.eq_or_lt with h|h
    · rw [h]
      norm_num
    have he (t : ℝ) : HasDerivAt (fun u => K u-u^2/2) (M t-t) t := by
      convert (gaussianLogGap_deriv hs.law v t).sub (((hasDerivAt_id' t).pow 2).div_const 2) using 1
      norm_num [M]
    obtain ⟨t,ht,et⟩ := exists_hasDerivAt_eq_slope _ _ h
      (fun t _ => (he t).continuousAt.continuousWithinAt) (fun t _ => he t)
    have hm : M b-b ≤ M t-t := (gaussianM_difference hs.law v).antitone ht.2.le
    rw [et,le_div_iff₀ (sub_pos.mpr h)] at hm
    linear_combination hm
  have hu : (v i-v j)*secRate (gaussianJ p v) (v i) (v j) = K b-K a := by
    rw [secRate,if_neg hd.ne,mul_div_cancel₀ _ (sub_pos.mpr hd).ne']
    have hj := fun t => (gaussianJ_pos hs.law v t).ne'
    simp only [a,b,K,logGap,neg_neg,Real.log_div (hj _) (hj _)]
    ring
  dsimp only
  rw [hu]
  change (v i-v j)^2/2-(v i-v j)*M b+(M b)^2 ≤ K b-K a
  rw [show v i-v j = b-a by unfold b a;ring]
  unfold z at h1 h2
  linear_combination h1 + h2

theorem gap9_rise_bound {d S U : ℝ} (hd : 0 < d) (hs : 0 < S) (hb : 0 < β)
    (hc : 3 ≤ β*S^2) (hu : S ≤ U+d/2)
    (hq : S ≤ d → d*U ≥ d^2/2-d*S+S^2) : β*S < rise d (β*U) := by
  rw [rise,if_neg hd.ne',lt_div_iff₀ hd]
  rcases le_total d (S/2) with h|h
  · have hh : 3*S/4 ≤ U := by linarith only [h,hu]
    have hp : 0 < U := by linarith only [hh,hs]
    have hm : 1 ≤ β*U^2 := by
      linarith only [hc,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh 2) hb.le]
    linarith only [rank_exp_quadratic (show 0 < d*(β*U) by positivity),
      mul_le_mul_of_nonneg_left hu (show 0 ≤ d*β by positivity),
      mul_le_mul_of_nonneg_left hm (show 0 ≤ d^2*β by positivity)]
  have ht := gap9_tangent (d*(β*U))
  rcases le_total d S with h1|h1
  · linarith only [ht,hc,mul_le_mul_of_nonneg_left hu (show 0 ≤ d*β by positivity),
      mul_nonneg hb.le (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h1)),
      mul_nonneg (show 0 ≤ β*S by positivity) (sub_nonneg.mpr h)]
  linarith only [ht,hc,mul_le_mul_of_nonneg_left (hq h1) hb.le,
    mul_nonneg hb.le (sq_nonneg (22*d-27*S))]

theorem gap9_fall_bound {e S V : ℝ} (he : 0 < e) (hs : 0 < S) (hb : 0 < β)
    (hc : 3 ≤ β*S^2) (hv : V ≤ S+e/2) : fall e (β*V) < β*S := by
  have hm : e*(β*V) < e*(β*S) + (e*(β*S))^2/2 := by
    linarith only [mul_le_mul_of_nonneg_left hv (show 0 ≤ e*β by positivity),
      mul_lt_mul_of_pos_left (show 1 < β*S^2 by linarith) (show 0 < e^2*β by positivity)]
  rw [fall,if_neg he.ne',div_lt_iff₀ he]
  linarith only [(rank_fall_majorant (show 0 ≤ e*(β*S) by positivity)).trans_lt
    (exp_lt_exp.mpr (neg_lt_neg hm))]

theorem PriceSolution.gap9_rank_cut (hs : PriceSolution α h p v) (ha : 1 < α)
    (hk : 0 < p k) (hkj : p k ≤ p j) (hji : p j ≤ p i) (hki : p k < p i)
    (hx : divided (scorePower p v α) (v i) (v j) ≤ divided (scorePower p v α) (v j) (v k)) :
    gaussianM p v (-v j) < gap9Radius (α-1) := by
  let J := gaussianJ p v
  let U := secRate J (v i) (v j)
  let V := secRate J (v j) (v k)
  let S := gaussianM p v (-v j)
  have hj := hk.trans_le hkj
  have hd := hs.rank_le ha hj hji
  have he := hs.rank_le ha hk hkj
  have h0 := hs.ordered ha hk hki
  have hb := sub_pos.mpr ha
  have hp : 0 < S := gaussianM_pos hs.law v _
  have hJ := gaussianJ_differentiable hs.law v
  have hpos := gaussianJ_pos hs.law v
  unfold scorePower at hx
  rw [rise_divided hJ hpos hd, fall_divided hJ hpos he] at hx
  have hle : rise (v i-v j) ((α-1)*U) ≤ fall (v j-v k) ((α-1)*V) :=
    le_of_mul_le_mul_left hx (rpow_pos_of_pos (hpos _) _)
  have hh : S < gap9Radius (α-1) := by
    by_contra! hm
    have hc : 3 ≤ (α-1)*S^2 := by
      unfold gap9Radius at hm
      have hc := pow_le_pow_left₀ (Real.sqrt_nonneg _) hm 2
      rw [Real.sq_sqrt (show 0 ≤ 3/(α-1) by positivity),div_le_iff₀ hb] at hc
      linarith only [hc]
    have hlu : S ≤ U+(v i-v j)/2 := by
      simpa only [S,gaussianM,neg_neg] using (secRate_bounds hs.law v hd).1
    have hlv : V ≤ S+(v j-v k)/2 := by
      simpa only [S,gaussianM,neg_neg] using (secRate_bounds hs.law v he).2
    have hl : (α-1)*S ≤ rise (v i-v j) ((α-1)*U) := by
      rcases hd.eq_or_lt with hd'|hd'
      · have h1 : S ≤ U := by linarith
        exact (mul_le_mul_of_nonneg_left h1 hb.le).trans (rank_rise_basic (sub_nonneg.mpr hd) _)
      exact (gap9_rise_bound (sub_pos.mpr hd') hp hb hc hlu (hs.gap9_area (hk.trans hki) hd')).le
    rcases he.eq_or_lt with he'|he'
    · have hd' := he'.symm.trans_lt h0
      have hh' := gap9_rise_bound (sub_pos.mpr hd') hp hb hc hlu (hs.gap9_area (hk.trans hki) hd')
      rw [show v j-v k = 0 by linarith,fall,if_pos rfl] at hle
      exact hh'.not_le (hle.trans (mul_le_mul_of_nonneg_left (by linarith) hb.le))
    exact (gap9_fall_bound (sub_pos.mpr he') hp hb hc hlv).not_le (hl.trans hle)
  exact hh

variable [NeZero n]

theorem PriceSolution.gap9_min_exception (hs : PriceSolution α h p v) (ha : 1 < α)
    (hm : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p)
    (hn : ¬smallEnd p) :
    (positiveSupport p).card ≤ 1 + rankN (gap9Radius (α-1)) := by
  obtain ⟨k,hk,ht⟩ := exists_min_image (positiveSupport p) p (card_pos.mp (support_pos hs.law))
  have hk' := mem_positiveSupport.mp hk
  obtain ⟨i,j,hj,hkj,hji,hne,hl⟩ :=
    rank_lower_pair hs.law (fun l h => ht l (mem_positiveSupport.mpr h)) hn
  have hr := hs.gap9_rank_cut ha hk' hkj hji.le (hkj.trans_lt hji)
    (hs.rank_min_split ha hk' hkj hji hne hm)
  have hc := rankN_size hs.law (erase_subset k (positiveSupport p))
    (fun l h => hs.rank_le ha hj (hl l h)) hr.le
  rw [card_erase_of_mem hk] at hc
  omega

theorem PriceSolution.gap9_max_exception (hs : PriceSolution α h p v) (ha : 1 < α)
    (hp : ∀ l, 0 < p l)
    (hm : IsLocalMaxOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p)
    (hn : ¬rankUpper p) :
    ∃ k, (∀ l, p k ≤ p l) ∧ (rankAbove p k).card ≤ rankN (gap9Radius (α-1)) := by
  obtain ⟨k,_,ht⟩ := exists_min_image univ p univ_nonempty
  have ht' (l) := ht l (mem_univ _)
  obtain ⟨i,j,hkj,hji,hne,hl⟩ := rank_upper_pair (fun l _ => ht' l) hp hn
  have hr := hs.gap9_rank_cut ha (hp k) hkj.le hji (hkj.trans_le hji)
    (hs.rank_max_split ha (hp k) hkj hji hne hm)
  exact ⟨k,ht',rankN_size hs.law (filter_subset _ _)
    (fun l h => hs.rank_le ha (hp j) (hl l h)) hr.le⟩

theorem gap9_radius_bound (hb : 1/70 ≤ β) :
    ((rankN (gap9Radius β)):ℝ) ≤ rankElementary 14.5 := by
  apply rank_index_bound (by norm_num)
  have hp : 0 < β := by linarith only [hb]
  rw [gap9Radius,Real.sqrt_le_iff]
  exact ⟨by norm_num,(div_le_iff₀ hp).mpr (by linarith only [hb])⟩

theorem gaussian_gap9_rank_min_shape (ha : 1 < α) (hn : ((1 + rankN (gap9Radius (α-1)) : ℕ) : ℝ) < exp h) (hp : Law p) (he : entropy α p = h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) : smallEnd p := by
  by_contra hf
  have hl := entropy_support_lower_bound hp ha
  rw [he] at hl
  obtain ⟨v,hs⟩ := min_solution ha hp he hm
  have hloc : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact isMinOn_iff.mp hm q ⟨hq.1,hq.2.1⟩
  exact hn.not_le (Nat.ceil_le.mp (hl.trans (hs.gap9_min_exception ha hloc hf)))

theorem gaussian_gap9_rank_min_iff (ha : 1 < α) (hn : ((1 + rankN (gap9Radius (α-1)) : ℕ) : ℝ) < exp h) (hp : Law p) (he : entropy α p = h) :
    IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p ↔ smallEnd p := by
  refine ⟨gaussian_gap9_rank_min_shape ha hn hp he,fun hs => ?_⟩
  have hα := ha
  have hh := (entropy_attainable_iff (NeZero.pos n) hα h).mp ⟨p,hp,he⟩
  obtain ⟨q,_,hq,eq,_,_,hb⟩ := gaussianWidth_extrema hα hh
  have hm : IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} q :=
    isMinOn_iff.mpr fun r hr => (hb r hr.1 hr.2).1
  obtain ⟨h2,hr⟩ := smallEnd_no_repeat hs
  obtain ⟨h3,ht⟩ := smallEnd_no_repeat (gaussian_gap9_rank_min_shape ha hn hq eq hm)
  obtain ⟨σ,hσ⟩ := min_left_orbit hα hp he h2 hr hq eq h3 ht
  have hw := (congrArg gaussianWidth hσ).trans (gaussianWidth_perm q σ)
  exact isMinOn_iff.mpr fun r h => hw.trans_le (isMinOn_iff.mp hm r h)

theorem gaussian_gap9_rank_P (ha : 1 < α) (hn : ((1 + rankN (gap9Radius (α-1)) : ℕ) : ℝ) < exp h) (hh : h ∈ Icc 0 (log n)) :
    ∃ P : Fin n → ℝ, Law P ∧ entropy α P = h ∧ Antitone P ∧
      (positiveSupport P).card = ⌈exp h⌉₊ ∧
      (TwoPattern P ⌈exp h⌉₊ 0 ∨ TwoPattern P (⌈exp h⌉₊-1) 1) ∧
      IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} P ∧
      ∀ q : Fin n → ℝ,
        (Law q ∧ entropy α q = h ∧ IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} q) ↔
          ∃ σ : Equiv.Perm (Fin n), q = P ∘ σ := by
  have hα := ha
  obtain ⟨P,hP,hE,hs,ht,ho⟩ := smallEnd_orbit (NeZero.pos n) hα hh
  obtain ⟨h2,hr⟩ := smallEnd_no_repeat hs
  obtain ⟨hN,hL⟩ := min_left_label hα hP hE h2 hr
  have hm := (gaussian_gap9_rank_min_iff ha hn hP hE).mpr hs
  refine ⟨P,hP,hE,ht,hN,hL,hm,?_⟩
  intro q
  constructor
  · rintro ⟨hq,he,hmin⟩
    exact ho q hq he (gaussian_gap9_rank_min_shape ha hn hq he hmin)
  rintro ⟨σ,rfl⟩
  exact ⟨law_permute hP σ,(entropy_permute α P σ).trans hE,
    isMinOn_iff.mpr fun r h => (gaussianWidth_perm P σ).trans_le (isMinOn_iff.mp hm r h)⟩

end Selection
