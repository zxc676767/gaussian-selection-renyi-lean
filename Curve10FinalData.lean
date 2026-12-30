import Full10Main
import Curve10RefWindow

/-! Simultaneous stationarity, slope and second-variation constraints
on every putative three-level minimum, with all multiplicities retained. -/
noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} {u c : Fin n → ℝ} {α h : ℝ} {i j k : Fin n}

def Curve10Variation (u c : Fin n → ℝ) (α : ℝ) (i j k : Fin n) : Prop :=
  let β := α-1
  let p := log (u i/u k)
  let q := log (u k/u j)
  let x := -c k
  let y := c k-c j
  let m := ((middleLabels (positiveSupport u) i j).card : ℝ)
  let U := gaussianM u c 0
  let S := gaussianM u c x
  let V := gaussianM u c (x+y)
  0 < x ∧ 0 < y ∧ 1 ≤ m ∧ 9/8*x ≤ p ∧ U*x ≤ p ∧ y*S ≤ q ∧ q ≤ y*V ∧
    y^2 ≤ 4*q ∧ y*V ≤ q+(1-1/((positiveSupport u).card:ℝ))*y^2/2 ∧
    β*S^2 < 3 ∧ (1/37 ≤ β → S < 10) ∧
    ∃ Λ, 0 < Λ ∧ β*x = Λ*(exp (β*p)-1) ∧ β*y = Λ*(1-exp (-(β*q))) ∧
      Λ*exp (β*p)*U < 1 ∧ 1 < Λ*S ∧ Λ*exp (-(β*q))*V < 1 ∧
      exp ((1-β)*q)*(S*exp (β*q)/V-Λ*S) +
        (y/x)^2*exp (-((1-β)*p))*(S*exp (β*(-p))/U-Λ*S) ≤ (1+y/x)^2*(Λ*S-1)/m ∧
      exp ((1-β)*q)*S*(exp (β*q)-1-β*y*V) ≤
        V*(1+y/x)^2*(β*y*S-1+exp (-(β*q)))

variable [NeZero n]

set_option maxHeartbeats 2400000 in
theorem PriceSolution.curve10_final_variation (hs : PriceSolution α h u c)
    (htest : Slide10Test) (ha : 1 < α)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hm : ∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k)
    (hmin : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u) :
    c i = 0 ∧ Curve10Variation u c α i j k := by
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
  have hkp := hki.trans_le (hf.stationary i hi).2.1
  obtain ⟨hb0,hm0,ht0⟩ := hs.full10_pair ha (hs.full10_window htest) hf hj hjk hkp
  have hD : 1 < Λ*gaussianM u c x := by
    rw [hs.near_ratio_eq hf hk,rpow_sub_one hk.ne'] at hm0
    unfold x Λ
    rw [gaussianM,neg_neg,← hs.mass k hk]
    convert hm0 using 1
    ring
  have hup : Λ*exp ((α-1)*p)*gaussianM u c 0 < 1 := by
    have htop' : gaussianJ u c 0 = u i := by rw [hs.mass i hi,htop]
    rw [htop',hs.near_ratio_eq hf hi,rpow_sub_one hi.ne',htop] at ht0
    have hpow : (u i)^(α-1) = (u k)^(α-1)*exp ((α-1)*p) := by
      rw [h1,endpoint_power hk]
    rw [gaussianM,neg_zero,htop']
    rw [hpow] at ht0
    unfold Λ
    convert ht0 using 1
    ring
  have hlow : Λ*exp (-((α-1)*q))*gaussianM u c (x+y) < 1 := by
    rw [hs.near_ratio_eq hf hj,rpow_sub_one hj.ne'] at hb0
    have hpow : (u j)^(α-1) = (u k)^(α-1)*exp (-((α-1)*q)) := by
      rw [h3,endpoint_power hk,mul_neg]
    rw [hsum,gaussianM,neg_neg,← hs.mass j hj]
    rw [hpow] at hb0
    unfold Λ
    convert hb0 using 1
    ring
  have hS0 := gaussianM_pos hs.law c x
  have hV0 := gaussianM_pos hs.law c (x+y)
  have hslope := (hs.rank_slope ha hf hk hki).trans (hs.rank_slope ha hf hj hjk).symm
  have hscore : (α-1)*(gaussianM u c x)^2 < 3 := by
    have hc := hs.gap9_rank_cut ha hj hjk.le hki.le hji hslope.le
    rw [hck,neg_neg,gap9Radius] at hc
    have hi' := pow_lt_pow_left₀ hc hS0.le (show (2:ℕ) ≠ 0 by decide)
    rw [sq_sqrt (by positivity)] at hi'
    linarith only [(lt_div_iff₀ hβ).mp hi']
  have h10 (hb : 1/37 ≤ α-1) : gaussianM u c x < 10 :=
    hs.curve10_ref_rank_cut ha hb hj hjk.le hki.le hji hslope.le
  obtain ⟨hSq,hVq⟩ := edge_moments hs.law hi' hj' hne hx hy hbot hr
  have hlast := reg8_last_cap hs.law c x hy hr
  have hres := reg8_rescale hβ hy (gaussianM_pos hs.law c 0) hS0 hV0 hm1 hΛ hD hup.le hy' ht
  exact ⟨htop,hx,hy,hm1,hp0,hu0,hSq,hlast,hsq,hVq,hscore,h10,Λ,hΛ,hx',hy',hup,hD,hlow,ht,hres⟩

end Selection
