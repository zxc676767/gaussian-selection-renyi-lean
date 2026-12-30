import Reg8Defect
import Reg8Jump
import Reg8Shift
import Reg8Tie
import Reg8Main
import ImprovedList

/-! Low-order two-level classification for minima, including the
entire low-entropy region and arbitrarily small terminal gaps. -/
noncomputable section
open Real Set Filter Topology
namespace Selection
variable {n : ℕ} [NeZero n] {u c : Fin n → ℝ} {α h : ℝ} {i j k : Fin n}

theorem reg8_score_span {k : ℕ} {p : Fin k → ℝ} (hp : Law p) (v : Fin k → ℝ)
    (x : ℝ) {y : ℝ} (hy : 0 < y) : gaussianM p v (x+y)-gaussianM p v x ≤ y := by
  have hle : gaussianM p v (x+y)-(x+y) < gaussianM p v x-x :=
    gaussianM_difference hp v (lt_add_of_pos_right x hy)
  linarith only [hle]

set_option maxHeartbeats 1600000 in
theorem PriceSolution.reg8_exclude (hs : PriceSolution α h u c)
    (ha : 1 < α) (hsmall : (α-1)*(2+8/3*log (2*((positiveSupport u).card:ℝ))) ≤ 0.000000000001)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hm : ∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k)
    (hmin : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u) :
    False := by
  let p := log (u i/u k)
  let q := log (u k/u j)
  let x := -c k
  let y := c k-c j
  have hβ := sub_pos.mpr ha
  have hk := hj.trans hjk
  have hi := hk.trans hki
  have hji := hjk.trans hki
  have hki' : k ≠ i := fun h => hki.ne (congrArg u h)
  have hkj' : k ≠ j := fun h => hjk.ne (congrArg u h.symm)
  have hne : i ≠ j := fun h => hji.ne (congrArg u h.symm)
  have hi' := mem_positiveSupport.mpr hi
  have hj' := mem_positiveSupport.mpr hj
  have hk' := mem_positiveSupport.mpr hk
  have hkm : k ∈ middleLabels (positiveSupport u) i j := by
    simp only [middleLabels,Finset.mem_erase]
    exact ⟨hkj',hki',hk'⟩
  have hmp := Finset.card_pos.mpr ⟨k,hkm⟩
  let m := ((middleLabels (positiveSupport u) i j).card : ℝ)
  have hm1 : 1 ≤ m := by
    unfold m
    exact_mod_cast (show 1 ≤ (middleLabels (positiveSupport u) i j).card by omega)
  obtain ⟨T,η,hf⟩ := hs.affine ha
  have hT := hf.mult
  have hc' : ∀ l ∈ positiveSupport u, c l = η + T*(u l)^(α-1) :=
    fun l h => (hf.price l (mem_positiveSupport.mp h)).2.2
  have htop : c i = 0 := by
    obtain ⟨l,hl,hl0⟩ := hs.top
    by_cases he : l = i
    · exact he ▸ hl0
    have hlu : u l < u i := by
      by_cases e : l = j
      · exact e.symm ▸ hji
      exact (hm l hl he e).trans_lt hki
    linarith only [hl0,hs.ordered ha hl hlu,(hf.price i hi).1]
  have hx : 0 < x := by unfold x; linarith only [htop,hs.ordered ha hk hki]
  have hy : 0 < y := sub_pos.mpr (hs.ordered ha hj hjk)
  have hsum : x+y = -c j := by unfold x y; ring
  have hck : c k = -x := (neg_neg _).symm
  have hmid : η+T*(u k)^(α-1) = -x := (hc' k hk').symm.trans hck
  have hbot : c j = -(x+y) := by rw [hsum,neg_neg]
  have h2 : ∀ l ∈ middleLabels (positiveSupport u) i j, u l = u k := by
    intro l hl
    simp only [middleLabels,Finset.mem_erase] at hl
    exact hm l (mem_positiveSupport.mp hl.2.2) hl.2.1 hl.1
  have h1 : u i = u k * exp p := by
    unfold p
    rw [exp_log (div_pos hi hk),mul_div_cancel₀ _ hk.ne']
  have h3 : u j = u k * exp (-q) := by
    unfold q
    rw [exp_neg,exp_log (div_pos hk hj),inv_div,mul_div_cancel₀ _ hk.ne']
  obtain ⟨hl,hr,hU,hS,hV⟩ :=
    profile_labels hs hi' hj' hne hmp hk hc' htop hmid hbot h1 h2 h3
  have hsq := score_gap_quadratic hs hx hy hr
  let Λ := T*(α-1)*(u k)^(α-1)
  have hΛ : 0 < Λ := mul_pos (mul_pos hT hβ) (rpow_pos_of_pos hk (α-1))
  have hj0 := hc' j hj'
  rw [hbot,h3,endpoint_power hk,mul_neg] at hj0
  have hy' : (α-1)*y = Λ*(1-exp (-((α-1)*q))) := by
    unfold Λ
    linarith only [congrArg ((α-1)*·) hj0,congrArg ((α-1)*·) hmid]
  have htang : c i*(y/x) - (η + T*(u k)^(α-1))*(1+y/x) + c j = 0 := by
    rw [htop,hmid,hbot]
    field_simp
    ring
  have ht := hs.tangent_defects ha hmin hc' hi' hj' hne (show
    ((middleLabels (positiveSupport u) i j).card : ℝ) = m from rfl) hk
    (gaussianM_pos hs.law c x) (gaussianM_pos hs.law c 0) (gaussianM_pos hs.law c (x+y))
    (by linarith only [hm1]) hT hji.ne.symm htang ⟨h1,hU⟩ hS ⟨h3,hV⟩
  have hlow : (α-1)*(2+8/3*log (2*((positiveSupport u).card:ℝ))) ≤ 1/250 := by
    linarith only [hsmall]
  have hgap : 0.003 < (α-1)*p := hs.reg8_face ha hlow hj hjk hki hm hmin
  have hir : NearExtremaRange α (positiveSupport u).card := Or.inl hlow
  have hn : (1:ℝ) ≤ (positiveSupport u).card := by
    exact_mod_cast (show 1 ≤ (positiveSupport u).card from support_pos hs.law)
  have hl0 := log_nonneg (show 1 ≤ 2*((positiveSupport u).card:ℝ) by linarith only [hn])
  have hb0 : α-1 ≤ 0.000000000001 := by
    linarith only [hsmall,mul_nonneg hβ.le hl0,hβ]
  have hu : (α-1)*(gaussianM u c 0)^2 ≤ 0.000000000001 := by
    linarith only [hsmall,mul_le_mul_of_nonneg_left hs.near_endpoint hβ.le]
  obtain ⟨he,hhigh⟩ := hs.reg8_tie ha hir hb0 hu hf hj hjk hki hx hy hck hbot
  have hup := hs.reg8_top ha hir hf hj hjk hki htop h1
  have hD : 1 < Λ*gaussianM u c x := hs.reg8_middle ha hir hf hj hjk hki
  have hS0 := gaussianM_pos hs.law c x
  have hV0 := gaussianM_pos hs.law c (x+y)
  have htest := reg8_rescale hβ hy (gaussianM_pos hs.law c 0) hS0 hV0 hm1 hΛ hD hup hy' ht
  have hq : 0 < q := log_pos ((one_lt_div hj).mpr hjk)
  obtain ⟨hSq,hVq⟩ := edge_moments hs.law hi' hj' hne hx hy hbot hr
  have hpS := (edge_trap hs.law hx hl (fun t _ => gaussianM_second_reg8 hs.law c t)).2.1
  have hratio := reg8_left_ratio hβ hx hy hS0 hSq hpS hgap
  rcases le_total ((α-1)*q) 0.005 with hz|hz
  · have hsp := reg8_score_span hs.law c x hy
    have hVq' := hVq.trans (reg8_quad_bound (by positivity) hsq)
    have hS2 := reg8_small_score hβ hS0 hV0 hSq hVq' hsp hhigh hz
    have hcap := reg8_last_slope hs.law c hy (x+y)
    rw [add_sub_cancel_right,hr] at hcap
    exact reg8_tiny_cost hβ hb0 hq hz hS0 hV0 hy (div_pos hy hx).le hratio
      hS2 hSq hcap hsp (reg8_shift hs.law c x hy hr) htest
  have hzy : 0.005 ≤ (α-1)*y*gaussianM u c (x+y) := by
    rw [mul_assoc]
    exact hz.trans (mul_le_mul_of_nonneg_left (reg8_last_cap hs.law c x hy hr) hβ.le)
  exact reg8_jump_cost hβ hb0 hq hz hS0 hV0 hy (div_pos hy hx).le hratio
    (hs.reg8_jump ha hir hx hy he hr hhigh hzy) htest

theorem PriceSolution.reg8_full (hs : PriceSolution α h u c)
    (ha : 1 < α) (hsmall : (α-1)*(2+8/3*log (2*((positiveSupport u).card:ℝ))) ≤ 0.000000000001)
    (hmin : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u) :
    (positiveMasses u).card ≤ 2 := by
  by_contra! h3
  have hlow : (α-1)*(2+8/3*log (2*((positiveSupport u).card:ℝ))) ≤ 1/250 := by
    linarith only [hsmall]
  obtain ⟨_,_,_,hj,hjk,hki,hm⟩ := (hs.near_min_shape ha (Or.inl hlow) hmin).labels h3
  exact hs.reg8_exclude ha hsmall hj hjk hki hm hmin

theorem gaussian_min_reg8_full (ha : 1 < α) (hu : Law u) (he : entropy α u = h)
    (hsmall : (α-1)*(2+8/3*log (2*((positiveSupport u).card:ℝ))) ≤ 0.000000000001)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} u) :
    (positiveMasses u).card ≤ 2 := by
  obtain ⟨c,hs⟩ := min_solution ha hu he hm
  refine hs.reg8_full ha hsmall ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact isMinOn_iff.mp hm q ⟨hq.1,hq.2.1⟩

theorem gaussian_min_reg8_dimension (ha : 1 < α) (hu : Law u) (he : entropy α u = h)
    (hsmall : (α-1)*(2+8/3*log (2*(n:ℝ))) ≤ 0.000000000001)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} u) :
    (positiveMasses u).card ≤ 2 := by
  have hpos : 0 < ((positiveSupport u).card:ℝ) := by exact_mod_cast support_pos hu
  have hN : ((positiveSupport u).card:ℝ) ≤ (n:ℝ) := by
    exact_mod_cast (show (positiveSupport u).card ≤ n by
      simpa using Finset.card_le_univ (positiveSupport u))
  have hlog := log_le_log (show 0 < 2*((positiveSupport u).card:ℝ) by positivity)
    (mul_le_mul_of_nonneg_left hN (by norm_num))
  refine gaussian_min_reg8_full ha hu he ?_ hm
  linarith only [hsmall,mul_le_mul_of_nonneg_left hlog (sub_pos.mpr ha).le]

/-- Either the full-entropy order window or the larger order window
above the exponentially small entropy boundary. -/
def Reg8Range (n : ℕ) (α h : ℝ) : Prop :=
  (α-1)*(2+8/3*log (2*(n:ℝ))) ≤ 0.000000000001 ∨
    ((α-1)*(2+8/3*log (2*(n:ℝ))) ≤ 1/250 ∧
      α/(2*(α-1))*exp (-(0.0015/(α-1))) ≤ h)

theorem gaussian_reg8_min_two (ha : 1 < α) (hr : Reg8Range n α h)
    (hu : Law u) (he : entropy α u = h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} u) :
    (positiveMasses u).card ≤ 2 := by
  rcases hr with h1|⟨h1,h2⟩
  · exact gaussian_min_reg8_dimension ha hu he h1 hm
  exact gaussian_reg8_dimension ha hu he h1 h2 hm

theorem gaussian_reg8_min_list_iff (ha : 1 < α) (hr : Reg8Range n α h)
    (hh : h ∈ Set.Icc 0 (log n)) :
    IsMinOn gaussianWidth (twoList n α h) u ↔
      IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} u := by
  obtain ⟨r,_,hu,he,_,_,hb⟩ := gaussianWidth_extrema ha hh
  have hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} r :=
    isMinOn_iff.mpr fun q hq => (hb q hq.1 hq.2).1
  exact gaussian_two_list_global_min ha ⟨r,hu,he,gaussian_reg8_min_two ha hr hu he hm,hm⟩

/-- The test is on a finite set of representatives. It includes all ties
and both entropy endpoints. -/
theorem gaussian_reg8_min_orbit_iff (ha : 1 < α) (hr : Reg8Range n α h)
    (hh : h ∈ Set.Icc 0 (log n)) :
    (Law u ∧ entropy α u = h ∧ IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} u) ↔
      ∃ q ∈ twoList n α h, IsMinOn gaussianWidth (twoList n α h) q ∧
        ∃ σ : Equiv.Perm (Fin n), u = q ∘ σ := by
  constructor
  · rintro ⟨hu,he,hm⟩
    obtain ⟨q,hq,σ,eq⟩ := twoList_orbit ha hu he (gaussian_reg8_min_two ha hr hu he hm)
    have hw := (congrArg gaussianWidth eq).trans (gaussianWidth_perm q σ)
    refine ⟨q,hq,(gaussian_reg8_min_list_iff ha hr hh).mpr ?_,σ,eq⟩
    exact isMinOn_iff.mpr fun r h => hw.symm.trans_le (isMinOn_iff.mp hm r h)
  rintro ⟨q,hq,hm,σ,rfl⟩
  have hq' := (gaussian_reg8_min_list_iff ha hr hh).mp hm
  exact ⟨law_permute hq.1 σ,(entropy_permute α q σ).trans hq.2.1,
    isMinOn_iff.mpr fun r h => (gaussianWidth_perm q σ).trans_le (isMinOn_iff.mp hq' r h)⟩

theorem gaussian_reg8_min_index (ha : 1 < α) (hr : Reg8Range n α h)
    (hu : Law u) (he : entropy α u = h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} u) :
    ∃! b ∈ twoGrid n h, TwoPattern u b.1 (b.2-b.1) := by
  obtain ⟨q,hq,σ,eq⟩ := twoList_orbit ha hu he (gaussian_reg8_min_two ha hr hu he hm)
  obtain ⟨b,⟨hb,ht⟩,hu'⟩ := twoIndex_unique ha hq
  rw [eq]
  refine ⟨b,⟨mem_twoGrid.mpr hb,ht.perm σ⟩,?_⟩
  rintro d ⟨hd,ht'⟩
  refine hu' d ⟨mem_twoGrid.mp hd,?_⟩
  have hs : (q ∘ σ) ∘ σ.symm = q := by ext i; simp
  exact hs ▸ ht'.perm σ.symm

end Selection


