import Gap9Short
import Gap9Chord

/-! Three distinct masses and their multiplicities without a dimension cap. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ}

theorem gap9_threshold_four : 1-log (normalLoss 4) ≤ 12 := by
  have he : log (4+1) ≤ 2 := by
    apply (log_le_iff_le_exp (by norm_num : (0:ℝ) < 4+1)).mpr
    rw [show exp 2 = exp 1 ^ 2 by rw [← exp_nat_mul];norm_num]
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
      (show (2.7:ℝ) ≤ exp 1 by linarith only [exp_one_gt_d9]) 2]
  apply (gap8_threshold_bound (show (0:ℝ) < 4 by norm_num)).trans
  exact (add_le_add (le_refl _) he).trans (by norm_num)

theorem PriceSolution.gap9_force (hs : PriceSolution α h p v)
    (hr : α-1 ≤ 1/70) {t : ℝ} (ht : 0 ≤ t)
    (he : deriv (gaussianM p v) t ≤ (α-1)*(gaussianM p v t)^2) :
    5 ≤ gaussianM p v t := by
  have hm := gaussianM_pos hs.law v t
  have hu := he.trans (mul_le_mul_of_nonneg_right hr (sq_nonneg (gaussianM p v t)))
  have h1 : 2.5 ≤ gaussianM p v t := by
    by_contra! h
    linarith only [hu,hs.near_curvature ht,pow_le_pow_left₀ hm.le h.le 2]
  have h2 : 3.14 ≤ gaussianM p v t := by
    by_contra! h
    linarith only [hu,hs.gap9_low ht h1,pow_le_pow_left₀ hm.le h.le 2]
  have h3 : 4.1 ≤ gaussianM p v t := by
    by_contra! h
    linarith only [hu,hs.gap8_quarter ht h2,pow_le_pow_left₀ hm.le h.le 2]
  by_contra! h
  have hsq : (gaussianM p v t)^2 < 5^2 := pow_lt_pow_left₀ h hm.le (by decide)
  linarith only [hu,hs.gap9_high ht h3,hsq]

theorem PriceSolution.gap9_strict (hs : PriceSolution α h p v)
    (hr : α-1 ≤ 1/70) {t : ℝ} (ht : 0 ≤ t)
    (he : deriv (gaussianM p v) t < (α-1)*(gaussianM p v t)^2) :
    25 < (gaussianM p v t)^2 := by
  have h5 := hs.gap9_force hr ht he.le
  have hu := he.trans_le (mul_le_mul_of_nonneg_right hr (sq_nonneg (gaussianM p v t)))
  linarith only [hu,hs.gap9_high ht (by linarith only [h5])]

theorem PriceSolution.gap9_contact (hs : PriceSolution α h p v) (ha : 1 < α)
    (hr : α-1 ≤ 1/70 ∨ 4 ≤ gaussianM p v 0) (t : ℝ) (ht : 0 < t)
    (he : deriv (gaussianM p v) t = (α-1)*(gaussianM p v t)^2)
    (hlog : log (1+(α-1)*t*gaussianM p v t)/(α-1) ≤ logGap (gaussianJ p v) t) :
    gaussianM p v t * deriv (deriv (gaussianM p v)) t < 2*(deriv (gaussianM p v) t)^2 := by
  have hm := gaussianM_pos hs.law v t
  obtain ⟨_,_,_,hv⟩ := hs.price
  rcases lt_or_ge (gaussianM p v t) 5 with hle|hmt
  · have hr := hr.resolve_left (fun h => not_lt_of_ge (hs.gap9_force h ht.le he.le) hle)
    have hy := gap9_barrier hs.law (fun i hi => (hv i hi).1) hs.top hr ht.le hle.le
    have h4 := hr.trans (gaussianM_increasing hs.law v ht).le
    linarith only [gap9_four hs.law (fun i hi => (hv i hi).1) hs.top ht.le h4 hy]
  have hy : 5/4 ≤ gaussianM p v t-t := by
    by_contra! hh
    have h1 := gaussian_long_gap hs.law (fun i hi => (hv i hi).1) hs.top t
      (by linarith only [hmt]) hh.le
    have h2 := long_contact_conflict ht hm (sub_pos.mpr ha)
      (he.symm.trans_lt (gaussianM_deriv_lt_one hs.law v t))
    exact (h1.trans h2).not_le hlog
  linarith only [gap8_five hs.law (fun i hi => (hv i hi).1) hs.top ht.le hmt hy]

theorem PriceSolution.gap9_three (hs : PriceSolution α h p v) (ha : 1 < α)
    (hr : α-1 ≤ 1/70 ∨ 4 ≤ gaussianM p v 0) : (positiveMasses p).card ≤ 3 := by
  by_contra! h
  obtain ⟨t,ht,_,_,_,_,he,hlog,hfail,_⟩ := hs.gap8_five_compact ha h
  exact (hs.gap9_contact ha hr t ht he hlog).not_le hfail

theorem PriceSolution.gap9_critical (hs : PriceSolution α h p v) (ha : 1 < α)
    (hr : α-1 ≤ 1/70 ∨ 4 ≤ gaussianM p v 0) (t : ℝ) (ht : 0 < t)
    (he : secantNumerator (logGap (gaussianJ p v)) (gaussianM p v) (α-1) t = 0) :
    deriv (gaussianM p v) t < (α-1)*(gaussianM p v t)^2 := by
  obtain ⟨hm,hc⟩ := gaussianM_smooth hs.law v
  exact secant_contact_reduction (sub_pos.mpr ha) (logGap_zero _ (gaussianJ_pos hs.law v _))
    (fun s _ => gaussianLogGap_deriv hs.law v s) (fun s _ => (hm s).hasDerivAt)
    (fun s _ => (hc s).hasDerivAt) (fun s _ => gaussianM_pos hs.law v s)
    (hs.gap9_contact ha hr) ht he

theorem PriceSolution.gap9_above (hs : PriceSolution α h p v) (ha : 1 < α)
    (hr : α-1 ≤ 1/70 ∨ 4 ≤ gaussianM p v 0) {x : ℝ} (hx : 0 < x)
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
    exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr (hs.gap9_critical ha hr u hup hu'))
  obtain ⟨y,hy,hyx⟩ := exists_between hx
  have hym : y ∈ Ioc (0 : ℝ) x := ⟨hy,hyx.le⟩
  refine lt_of_le_of_lt (le_of_tendsto ht ?_) (hi hym (right_mem_Ioc.mpr hx) hyx)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hy)]
    with t ht hlt
  exact (hi ⟨ht,(lt_trans hlt hyx).le⟩ hym hlt).le


variable {c : Fin n → ℝ} {T η : ℝ} {i j k : Fin n}

theorem PriceSolution.gap9_top (hs : PriceSolution α h p c) (ha : 1 < α)
    (hr : α-1 ≤ 1/70 ∨ 4 ≤ gaussianM p c 0)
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
  have hu := hs.gap9_above ha hr hx hz
  rw [(hf.stationary i hi).secant hf.order hf.mult hiP] at hu
  change T*(P^β*splitSlope K M β (priceGap β T P P)) < 1
  have hzero : K 0 = 0 := logGap_zero _ (hf.pos _)
  simp only [splitSlope,priceGap,sub_self,mul_zero,hzero,exp_zero,mul_one]
  rw [← mul_assoc,mul_comm]
  exact (lt_div_iff₀ ht).mp hu

theorem PriceSolution.gap9_pair (hs : PriceSolution α h p c) (ha : 1 < α)
    (hr : α-1 ≤ 1/70 ∨ 4 ≤ gaussianM p c 0)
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
    (hs.gap9_critical ha hr) hf.order hx (priceGap_strict hf.order hf.mult P hi hij) he
  rw [← (hf.stationary j hj).split_identity hf.order hf.mult hjP] at h1
  rw [← (hf.stationary i hi).split_identity hf.order hf.mult (hij.trans hjP)] at h2
  have hmid : 1 < nearRatio p c α T (p j) := by
    have h := sub_pos.mp (pos_of_mul_pos_right h1 hx.le)
    rw [div_lt_iff₀ ht,mul_comm,mul_assoc] at h
    exact h
  refine ⟨?_,hmid,hs.gap9_top ha hr hf hj hjP hmid.le⟩
  have hl := sub_neg.mp (neg_of_mul_neg_right h2 hy.le)
  rw [lt_div_iff₀ ht,mul_comm,mul_assoc] at hl
  exact hl


section Extrema
variable [NeZero n]

theorem PriceSolution.gap9_min_shape (hs : PriceSolution α h p c) (ha : 1 < α)
    (hr : α-1 ≤ 1/70 ∨ 4 ≤ gaussianM p c 0)
    (hm : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p) :
    NearMinimumShape p := by
  obtain ⟨T,η,hf⟩ := hs.affine ha
  refine ⟨hs.gap9_three ha hr,?_,?_⟩
  · rintro i j hi hij ⟨h1,h2⟩
    have hj := hi.trans hij
    have hl := hs.near_repeat ha hf hm hi hj hij.ne h1
    rcases (hf.stationary j hj).2.1.eq_or_lt with he|he
    · have hu := hs.near_repeat ha hf hm hj hi hij.ne.symm h2
      rw [he] at hu
      exact (not_lt_of_ge hu) (hs.gap9_top ha hr hf hi (hij.trans_eq he) hl)
    exact (not_lt_of_ge hl) (hs.gap9_pair ha hr hf hi hij he).1
  intro i j k hi hij hjk
  have hj := hi.trans hij
  have hk := hj.trans hjk
  have ht := (hf.stationary k hk).2.1
  obtain ⟨hl,hmid,hu⟩ := hs.gap9_pair ha hr hf hi hij (hjk.trans_le ht)
  refine ⟨fun h => (not_lt_of_ge (hs.near_repeat ha hf hm hi hj hij.ne h)) hl,?_⟩
  intro h
  rcases ht.eq_or_lt with he|he
  · have hrep := hs.near_repeat ha hf hm hk hj hjk.ne.symm h
    rw [he] at hrep
    exact (not_lt_of_ge hrep) hu
  exact (not_lt_of_ge hmid.le) (hs.gap9_pair ha hr hf hj hjk he).1

theorem gaussian_gap9_min_shape (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hr : α-1 ≤ 1/70 ∨ α*(1-log (normalLoss 4)) ≤ (α-1)*h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    NearMinimumShape p := by
  obtain ⟨c,hs⟩ := min_solution ha hp he hm
  apply hs.gap9_min_shape ha (hr.imp_right (hs.gap8_entropy_score ha))
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact isMinOn_iff.mp hm q ⟨hq.1,hq.2.1⟩

theorem PriceSolution.gap9_max_shape (hs : PriceSolution α h p c) (ha : 1 < α)
    (hr : α-1 ≤ 1/70 ∨ 4 ≤ gaussianM p c 0)
    (hm : IsLocalMaxOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p) :
    (positiveMasses p).card ≤ 3 ∧
      ∀ i j k, 0 < p i → p i < p j → p j < p k → ¬ MassRepeated p (p j) := by
  obtain ⟨T,η,hf⟩ := hs.affine ha
  refine ⟨hs.gap9_three ha hr,?_⟩
  rintro i j k hi hij hjk ⟨a,b,hab,ha',hb'⟩
  have hia := hij.trans_eq ha'.symm
  have hak := ha'.trans_lt hjk
  have h := gaussian_max_exchange hs ha (hi.trans hia) hf hab (ha'.trans hb'.symm) hak hm
  rw [← hs.near_ratio_eq hf (hi.trans hia)] at h
  exact (not_lt_of_ge h) (hs.gap9_pair ha hr hf hi hia
    (hak.trans_le (hf.stationary k ((hi.trans hia).trans hak)).2.1)).2.1

theorem gaussian_gap9_max_shape (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hr : α-1 ≤ 1/70 ∨ α*(1-log (normalLoss 4)) ≤ (α-1)*h)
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
  apply hs.gap9_max_shape ha (hr.imp_right (hs.gap8_entropy_score ha))
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact isMaxOn_iff.mp hm q ⟨hq.1,hq.2.1⟩

end Extrema

section Obstruction
variable {u : Fin n → ℝ}

theorem PriceSolution.gap9_three_gap (hs : PriceSolution α h u c)
    (ha : 1 < α) (hr : α-1 ≤ 1/70)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i) (htop : c i = 0)
    (hn : (positiveSupport u).card = 3) :
    17 < log (u i / u k) + log (u k / u j) := by
  have hk := hj.trans hjk
  have hi := hk.trans hki
  have hne : i ≠ j := fun h => (hjk.trans hki).ne (congrArg u h.symm)
  obtain ⟨T,η,hf⟩ := hs.affine ha
  have hP : u i = gaussianJ u c 0 := by rw [← htop]; exact hs.mass i hi
  have hkp := hki.trans_eq hP
  have hp := priceGap_pos hf.order hf.mult hk hkp
  have hp' := priceGap_strict hf.order hf.mult (gaussianJ u c 0) hj hjk
  have he := ((hf.stationary k hk).secant hf.order hf.mult hkp).trans
    ((hf.stationary j hj).secant hf.order hf.mult (hjk.trans hkp)).symm
  obtain ⟨t,ht,hz⟩ := localCut_zero (fun t _ => gaussianLogGap_deriv hs.law c t) hp hp' he
  have ht0 := hp.trans ht.1
  have htj := ht.2.trans_eq (hf.price_diff hj)
  have hm := hs.gap9_strict hr ht0.le (hs.gap9_critical ha (Or.inl hr) t ht0 hz)
  have hsum : c j = -(t+(-c j-t)) := by ring
  have hw := profile_square_growth hs.law ht0 (sub_pos.mpr htj)
    (profile_fisher_cap hs.law (mem_positiveSupport.mpr hi) (mem_positiveSupport.mpr hj) hne hsum)
  rw [hn] at hw
  norm_num at hw
  have h0 := triad_score_cap hs.law hn (v := c) (fun l hl => (hf.price l hl).1)
  have hmo : StrictMono (logGap (gaussianJ u c)) := by
    apply strictMono_of_deriv_pos
    intro s
    rw [(gaussianLogGap_deriv hs.law c s).deriv]
    exact gaussianM_pos hs.law c _
  have hg := hmo htj
  have hq : logGap (gaussianJ u c) (-c j) = log (u i / u k) + log (u k / u j) := by
    rw [logGap,neg_neg,← hP,← hs.mass j hj,log_div hi.ne' hj.ne',
      log_div hi.ne' hk.ne',log_div hk.ne' hj.ne']
    ring
  rw [hq] at hg
  linarith only [hw,hg,hm,pow_le_pow_left₀ (gaussianM_pos hs.law c 0).le h0.le 2]

variable [NeZero n]

theorem PriceSolution.gap9_min_obstruction (hs : PriceSolution α h u c)
    (ha : 1 < α) (hr : α-1 ≤ 1/70)
    (hmin : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u)
    (h3 : 2 < (positiveMasses u).card) :
    ∃ j, 0 < u j ∧ regFailure u c (α-1) (-c j) := by
  obtain ⟨i,j,k,hj,hjk,hki,hm⟩ := (hs.gap9_min_shape ha (Or.inl hr) hmin).labels h3
  have hh := hr
  rcases hs.reg_obstruction ha (by linarith only [hh]) hj hjk hki hm hmin with h|h
  · exact ⟨j,hj,h⟩
  obtain ⟨hn,hp,_,hq,_,_,hsplit⟩ := h
  have hk := hj.trans hjk
  have hi := hk.trans hki
  obtain ⟨_,_,_,hc⟩ := hs.price
  have htop : c i = 0 := by
    obtain ⟨l,hl,hl0⟩ := hs.top
    by_cases he : l = i
    · exact he ▸ hl0
    have hlu : u l < u i := by
      by_cases e : l = j
      · exact e.symm ▸ (hjk.trans hki)
      exact (hm l hl he e).trans_lt hki
    linarith only [hl0,hs.ordered ha hl hlu,(hc i hi).1]
  have hg := hs.gap9_three_gap ha hr hj hjk hki htop hn
  rcases hsplit with hl|hl
  · linarith only [hp,hl,hg]
  have hx : 0 < -c k := by linarith only [htop,hs.ordered ha hk hki]
  have h0 := triad_score_cap hs.law hn (v := c) (fun l hl => (hc l hl).1)
  have h1 : gaussianM u c (-c k)-(-c k) < gaussianM u c 0-0 :=
    gaussianM_difference hs.law c hx
  have hs' : gaussianM u c (-c k) ≤ 2 := by linarith only [h0,h1,hl]
  have hp' := (cone_first hs.law c hx).2.trans (mul_le_mul_of_nonneg_right hs' hx.le)
  have hP : u i = gaussianJ u c 0 := by rw [← htop]; exact hs.mass i hi
  rw [logGap,neg_neg,← hP,← hs.mass k hk] at hp'
  linarith only [hg,hq,hp',hl]

theorem gaussian_gap9_min_obstruction (ha : 1 < α) (hp : Law u) (he : entropy α u = h)
    (hr : α-1 ≤ 1/70)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} u) :
    (positiveMasses u).card ≤ 2 ∨
      ∃ c, PriceSolution α h u c ∧ ∃ j, 0 < u j ∧ regFailure u c (α-1) (-c j) := by
  rcases le_or_gt (positiveMasses u).card 2 with h|h3
  · exact Or.inl h
  obtain ⟨c,hs⟩ := min_solution ha hp he hm
  refine Or.inr ⟨c,hs,hs.gap9_min_obstruction ha hr ?_ h3⟩
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact isMinOn_iff.mp hm q ⟨hq.1,hq.2.1⟩

end Obstruction

theorem gaussian_gap9_elementary_three [NeZero n] (ha : 1 < α) (hp : Law p)
    (he : entropy α p = h) (hr : α-1 ≤ 1/70 ∨ α*12 ≤ (α-1)*h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p ∨
      IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (positiveMasses p).card ≤ 3 := by
  have hh := hr.imp_right (fun h0 =>
    (mul_le_mul_of_nonneg_left gap9_threshold_four (zero_lt_one.trans ha).le).trans h0)
  rcases hm with hm|hm
  · exact (gaussian_gap9_min_shape ha hp he hh hm).1
  exact (gaussian_gap9_max_shape ha hp he hh hm).1

end Selection

