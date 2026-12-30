import Curve10RefHigh
import Curve10RefCost
import Curve10RefPeak
import Curve10RefJump

noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} [NeZero n] {u c : Fin n → ℝ} {α h : ℝ} {i j k : Fin n}

set_option maxHeartbeats 2400000 in
theorem PriceSolution.curve10_ref_block (hs : PriceSolution α h u c)
    (ha : 1 < α) (hb0 : α-1 ≤ 1/37)
    (hwin : α-1 ≤ 1/70 ∨
      (8 ≤ gaussianM u c (-c k) ∧ 1.11 ≤ (α-1)*(gaussianM u c (-c k))^2))
    (hd : gaussianM u c (-c j)-(-c j) ≤ 3 ∧
      (2.6 ≤ gaussianM u c (-c j)-(-c j) → gaussianM u c 0 ≤ 3))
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
  obtain ⟨hp0,hu0⟩ := edge_rate hs hi' hk' htop hck hx hl
  have hsq := score_gap_quadratic hs hx hy hr
  let Λ := T*(α-1)*(u k)^(α-1)
  have hΛ : 0 < Λ := mul_pos (mul_pos hT hβ) (rpow_pos_of_pos hk (α-1))
  have hi0 := hc' i hi'
  have hj0 := hc' j hj'
  rw [htop,h1,endpoint_power hk] at hi0
  rw [hbot,h3,endpoint_power hk,mul_neg] at hj0
  have hx' : (α-1)*x = Λ*(exp ((α-1)*p)-1) := by
    unfold Λ
    linarith only [congrArg ((α-1)*·) hi0,congrArg ((α-1)*·) hmid]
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
  have hir := hb0
  have hup := hs.curve10_ref_top ha hir hf hj hjk hki htop h1
  have hD : 1 < Λ*gaussianM u c x := hs.curve10_ref_middle ha hir hf hj hjk hki
  have hS0 := gaussianM_pos hs.law c x
  have hV0 := gaussianM_pos hs.law c (x+y)
  have hq : 0 < q := log_pos ((one_lt_div hj).mpr hjk)
  obtain ⟨hSq,_⟩ := edge_moments hs.law hi' hj' hne hx hy hbot hr
  have htrap0 := fun s (_ : s ∈ Icc (0:ℝ) x) => gaussianM_second_reg8 hs.law c s
  obtain ⟨hpu,hps,hsx,htrap⟩ := edge_trap hs.law hx hl htrap0
  have heq : gapSecant (logGap (gaussianJ u c)) (α-1) x =
      gapSecant (logGap (gaussianJ u c)) (α-1) (x+y) := by
    have hkp := hki.trans_le (hf.stationary i hi).2.1
    have he := ((hf.stationary k hk).secant hf.order hf.mult hkp).trans
      ((hf.stationary j hj).secant hf.order hf.mult (hjk.trans hkp)).symm
    rw [hf.price_diff hk,hf.price_diff hj,hck,hbot,neg_neg,neg_neg] at he
    exact he
  rw [hbot,neg_neg] at hd
  have hhigh : 1.11 < (α-1)*(gaussianM u c (x+y))^2 := by
    rcases hwin with hw|⟨_,hw⟩
    · exact hs.curve10_ref_peak ha hw hx (lt_add_of_pos_right _ hy) heq hd.1 hd.2
    exact hw.trans_lt (mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ ((gaussianM_increasing hs.law c) (lt_add_of_pos_right x hy))
        hS0.le (show (2:ℕ) ≠ 0 by decide)) hβ)
  have hlast : (α-1)*q ≤ (α-1)*y*gaussianM u c (x+y) := by
    rw [mul_assoc (α-1) y]
    exact mul_le_mul_of_nonneg_left (reg8_last_cap hs.law c x hy hr) hβ.le
  have jump (hz : 0.06 < (α-1)*q) :=
    hs.curve10_ref_jump ha hir hx hy heq hr hhigh (hz.le.trans hlast)
  by_cases hz : (α-1)*q ≤ 0.06 ∨ q ≤ 20
  · have hsp := reg8_score_span hs.law c x hy
    have hcap := reg8_last_slope hs.law c hy (x+y)
    rw [add_sub_cancel_right,hr] at hcap
    have htest := reg8_rescale hβ hy (gaussianM_pos hs.law c 0) hS0 hV0 hm1 hΛ hD hup hy' ht
    have hle := ((gaussianM_increasing hs.law c) (lt_add_of_pos_right x hy)).le
    by_cases hw : α-1 ≤ 1/70
    · exact curve10_ref_cost hβ hw hq hz hx hS0 hV0 hy hSq hcap hsp hle hd.1 hhigh
        (curve10_ref_span hs.law hy hr)
        (curve10_quad_trap hs.law c x hy hr)
        (fun h => (mul_le_mul_of_nonneg_left hlast (by norm_num : (0:ℝ) ≤ 0.0019)).trans (jump h))
        htest
    obtain ⟨h8,h111⟩ := hwin.resolve_left hw
    have h20 : q ≤ 20 := by
      rcases hz with hz|hz
      · linarith only [hz,mul_lt_mul_of_pos_right (lt_of_not_ge hw) hq]
      exact hz
    exact curve10_ref_high hβ hb0 hq h20 hx h8 hV0 hy hSq hcap hsp hle hd.1 h111
      (curve10_quad_trap hs.law c x hy hr) htest
  push_neg at hz
  have hjump := jump hz.1
  have hcost := curve9_jump hβ hy hS0 hV0 hΛ hD.le hy'
    (le_trans (mul_le_mul_of_nonneg_right (show (0.0001:ℝ) ≤ 0.0019 by norm_num)
      (mul_pos (mul_pos hβ hy) hV0).le) hjump)
  have hd' : Λ*gaussianM u c x*(exp ((α-1)*p)-1) = (α-1)*x*gaussianM u c x := by
    rw [hx']; ring
  have hbound := reg8_cancel hβ (by linarith only [hir]) hx hy (gaussianM_pos hs.law c 0)
    ((gaussianM_increasing hs.law c) hx).le hm1 hD.le (by norm_num : (0:ℝ) ≤ 29/6)
    hp0 hu0 hpu hps hsx htrap hd' rfl ht
  have hscore : (α-1)*(gaussianM u c x)^2 ≤ 3 := by
    have hslope := (hs.rank_slope ha hf hk hki).trans (hs.rank_slope ha hf hj hjk).symm
    have hc := hs.gap9_rank_cut ha hj hjk.le hki.le hji hslope.le
    rw [hck,neg_neg,gap9Radius] at hc
    have hi' := pow_le_pow_left₀ hS0.le hc.le 2
    rw [sq_sqrt (by positivity)] at hi'
    linarith only [(le_div_iff₀ hβ).mp hi']
  have hx2 : x/2 ≤ gaussianM u c x := hs.half_gap _
  have hx' : x ≤ 2*gaussianM u c x := by
    rw [mul_comm]
    exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mp hx2
  exact (not_le.mpr (curve10_ref_growth hβ hir ((show (0.005:ℝ) ≤ 0.06 by norm_num).trans hz.1.le) hz.2.le hscore hx' hsq))
    (hcost.trans hbound)

/-- On the enlarged order window, a fixed-face minimum with a pricing
solution has at most two distinct positive coordinate values. -/
theorem PriceSolution.curve10_ref_two (hs : PriceSolution α h u c)
    (ha : 1 < α) (hb : α-1 ≤ 1/70)
    (hmin : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u) :
    (positiveMasses u).card ≤ 2 := by
  by_contra! h3
  obtain ⟨i,j,k,hj,hjk,hki,hm⟩ := (hs.short9_min_shape ha (Or.inl (by linarith only [hb])) hmin).labels h3
  have h37 : α-1 ≤ 1/37 := by linarith only [hb]
  have hd := hs.curve10_ref_ceiling ha h37 hj hjk hki hm hmin h3
  exact hs.curve10_ref_block ha h37 (Or.inl hb) hd hj hjk hki hm hmin

theorem gaussian_curve10_ref_two (ha : 1 < α) (hb : α-1 ≤ 1/70)
    (hp : Law u) (he : entropy α u = h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} u) :
    (positiveMasses u).card ≤ 2 := by
  obtain ⟨c,hs⟩ := min_solution ha hp he hm
  apply hs.curve10_ref_two ha hb
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact isMinOn_iff.mp hm q ⟨hq.1,hq.2.1⟩

end Selection