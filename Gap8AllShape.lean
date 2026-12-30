import Gap8Universal

/-! Uniform multiplicity statements without a dimension ceiling. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ}

theorem PriceSolution.gap8_all_above (hs : PriceSolution α h p v) (ha : 1 < α)
    (hr : α-1 ≤ 1/250) {x : ℝ} (hx : 0 < x)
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
    exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr (hs.gap8_all_critical ha hr u hup hu'))
  obtain ⟨y,hy,hyx⟩ := exists_between hx
  have hym : y ∈ Ioc (0 : ℝ) x := ⟨hy,hyx.le⟩
  refine lt_of_le_of_lt (le_of_tendsto ht ?_) (hi hym (right_mem_Ioc.mpr hx) hyx)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hy)]
    with t ht hlt
  exact (hi ⟨ht,(lt_trans hlt hyx).le⟩ hym hlt).le


variable {c : Fin n → ℝ} {T η : ℝ} {i j k : Fin n}

theorem PriceSolution.gap8_all_top (hs : PriceSolution α h p c) (ha : 1 < α)
    (hr : α-1 ≤ 1/250)
    (hf : AffinePricing (gaussianJ p c) p c (α-1) T η)
    (hi : 0 < p i) (hiP : p i < gaussianJ p c 0)
    (hle : 1 ≤ nearRatio p c α T (p i)) :
    nearRatio p c α T (gaussianJ p c 0) < 1 := by
  let P := gaussianJ p c 0
  let β := α-1
  let K := logGap (gaussianJ p c)
  let M := gaussianM p c
  let x := priceGap β T P (p i)
  have hx : 0 < x := priceGap_pos hf.order hf.mult hi hiP
  have ht : 0 < T*P^β := mul_pos hf.mult (rpow_pos_of_pos (hf.pos _) _)
  have hl : 1/(T*P^β) ≤ splitSlope K M β x := by
    rw [div_le_iff₀ ht,mul_comm,mul_assoc]
    exact hle
  have hz := (mul_nonneg hx.le (sub_nonneg.mpr hl)).trans_eq
    ((hf.stationary i hi).split_identity hf.order hf.mult hiP M)
  have hu := hs.gap8_all_above ha hr hx hz
  rw [(hf.stationary i hi).secant hf.order hf.mult hiP] at hu
  change T*(P^β*splitSlope K M β (priceGap β T P P)) < 1
  have hzero : K 0 = 0 := logGap_zero _ (hf.pos _)
  simp only [splitSlope,priceGap,sub_self,mul_zero,hzero,exp_zero,mul_one]
  rw [← mul_assoc,mul_comm]
  exact (lt_div_iff₀ ht).mp hu

theorem PriceSolution.gap8_all_pair (hs : PriceSolution α h p c) (ha : 1 < α)
    (hr : α-1 ≤ 1/250)
    (hf : AffinePricing (gaussianJ p c) p c (α-1) T η)
    (hi : 0 < p i) (hij : p i < p j) (hjP : p j < gaussianJ p c 0) :
    nearRatio p c α T (p i) < 1 ∧ 1 < nearRatio p c α T (p j) ∧
      nearRatio p c α T (gaussianJ p c 0) < 1 := by
  let P := gaussianJ p c 0
  let β := α-1
  have hj := hi.trans hij
  have ht : 0 < T*P^β := mul_pos hf.mult (rpow_pos_of_pos (hf.pos _) _)
  have hx := priceGap_pos hf.order hf.mult hj hjP
  have hy := priceGap_pos hf.order hf.mult hi (hij.trans hjP)
  have he := ((hf.stationary j hj).secant hf.order hf.mult hjP).trans
    ((hf.stationary i hi).secant hf.order hf.mult (hij.trans hjP)).symm
  obtain ⟨h1,h2⟩ := single_secant_pair
    (fun t _ => gaussianLogGap_deriv hs.law c t)
    (fun t _ => ((gaussianM_smooth hs.law c).1 t).hasDerivAt)
    (hs.gap8_all_critical ha hr) hf.order hx (priceGap_strict hf.order hf.mult P hi hij) he
  rw [← (hf.stationary j hj).split_identity hf.order hf.mult hjP] at h1
  rw [← (hf.stationary i hi).split_identity hf.order hf.mult (hij.trans hjP)] at h2
  have hmid : 1 < nearRatio p c α T (p j) := by
    have h := sub_pos.mp (pos_of_mul_pos_right h1 hx.le)
    rw [div_lt_iff₀ ht,mul_comm,mul_assoc] at h
    exact h
  refine ⟨?_,hmid,hs.gap8_all_top ha hr hf hj hjP hmid.le⟩
  have hl := sub_neg.mp (neg_of_mul_neg_right h2 hy.le)
  rw [lt_div_iff₀ ht,mul_comm,mul_assoc] at hl
  exact hl


section Extrema
variable [NeZero n]

theorem PriceSolution.gap8_all_min_shape (hs : PriceSolution α h p c) (ha : 1 < α)
    (hr : α-1 ≤ 1/250)
    (hm : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p) :
    NearMinimumShape p := by
  obtain ⟨T,η,hf⟩ := hs.affine ha
  refine ⟨hs.gap8_all_three ha hr,?_,?_⟩
  · rintro i j hi hij ⟨h1,h2⟩
    have hj := hi.trans hij
    have hl := hs.near_repeat ha hf hm hi hj hij.ne h1
    rcases (hf.stationary j hj).2.1.eq_or_lt with he|he
    · have hu := hs.near_repeat ha hf hm hj hi hij.ne.symm h2
      rw [he] at hu
      exact (not_lt_of_ge hu) (hs.gap8_all_top ha hr hf hi (hij.trans_eq he) hl)
    exact (not_lt_of_ge hl) (hs.gap8_all_pair ha hr hf hi hij he).1
  intro i j k hi hij hjk
  have hj := hi.trans hij
  have hk := hj.trans hjk
  have ht := (hf.stationary k hk).2.1
  obtain ⟨hl,hmid,hu⟩ := hs.gap8_all_pair ha hr hf hi hij (hjk.trans_le ht)
  refine ⟨fun h => (not_lt_of_ge (hs.near_repeat ha hf hm hi hj hij.ne h)) hl,?_⟩
  intro h
  rcases ht.eq_or_lt with he|he
  · have hrep := hs.near_repeat ha hf hm hk hj hjk.ne.symm h
    rw [he] at hrep
    exact (not_lt_of_ge hrep) hu
  exact (not_lt_of_ge hmid.le) (hs.gap8_all_pair ha hr hf hj hjk he).1

theorem gaussian_gap8_all_min_shape (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hr : α-1 ≤ 1/250)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    NearMinimumShape p := by
  obtain ⟨c,hs⟩ := min_solution ha hp he hm
  apply hs.gap8_all_min_shape ha hr
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact isMinOn_iff.mp hm q ⟨hq.1,hq.2.1⟩

theorem PriceSolution.gap8_all_max_shape (hs : PriceSolution α h p c) (ha : 1 < α)
    (hr : α-1 ≤ 1/250)
    (hm : IsLocalMaxOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p) :
    (positiveMasses p).card ≤ 3 ∧
      ∀ i j k, 0 < p i → p i < p j → p j < p k → ¬ MassRepeated p (p j) := by
  obtain ⟨T,η,hf⟩ := hs.affine ha
  refine ⟨hs.gap8_all_three ha hr,?_⟩
  rintro i j k hi hij hjk ⟨a,b,hab,ha',hb'⟩
  have hia := hij.trans_eq ha'.symm
  have hak := ha'.trans_lt hjk
  have h := gaussian_max_exchange hs ha (hi.trans hia) hf hab (ha'.trans hb'.symm) hak hm
  rw [← hs.near_ratio_eq hf (hi.trans hia)] at h
  exact (not_lt_of_ge h) (hs.gap8_all_pair ha hr hf hi hia
    (hak.trans_le (hf.stationary k ((hi.trans hia).trans hak)).2.1)).2.1

theorem gaussian_gap8_all_max_shape (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hr : α-1 ≤ 1/250)
    (hm : IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (positiveMasses p).card ≤ 3 ∧
      ∀ i j k, 0 < p i → p i < p j → p j < p k → ¬ MassRepeated p (p j) := by
  have hEnd (hu : (positiveMasses p).card ≤ 1) :
      (positiveMasses p).card ≤ 3 ∧
        ∀ i j k, 0 < p i → p i < p j → p j < p k → ¬ MassRepeated p (p j) := by
    refine ⟨by omega,?_⟩
    intro i j k hi hij hjk _
    exact hij.ne (Finset.card_le_one.mp hu _ (mem_positiveMasses.mpr ⟨i,hi,rfl⟩) _
      (mem_positiveMasses.mpr ⟨j,hi.trans hij,rfl⟩))
  rcases ((entropy_nonneg hp ha).trans_eq he).eq_or_lt with h0|hh
  · exact hEnd (near_entropy_endpoint ha hp he (Or.inl h0.symm))
  rcases (he.symm.trans_le (entropy_le_log hp ha)).eq_or_lt with hu|hu
  · exact hEnd (near_entropy_endpoint ha hp he (Or.inr hu))
  obtain ⟨v,hs,_⟩ := max_solution ha hh hu hp he hm
  apply hs.gap8_all_max_shape ha hr
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact isMaxOn_iff.mp hm q ⟨hq.1,hq.2.1⟩

end Extrema

end Selection
