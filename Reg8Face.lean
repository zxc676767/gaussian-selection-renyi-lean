import Reg8Exclude

/-! A uniform order-dependent obstruction at a three-level minimum.
The upper mass must exceed every other positive probability by a
specified exponential factor, regardless of the support size. -/
noncomputable section
open Set Real
namespace Selection

variable {n : ℕ} [NeZero n] {u c : Fin n → ℝ} {α h : ℝ} {i j k : Fin n}

theorem reg8_quad_bound {N y q : ℝ} (hN : 0 ≤ N) (hsq : y^2 ≤ 4*q) :
    q + (1-1/N) * y^2 / 2 ≤ 3*q := by
  linarith only [hsq,mul_nonneg (show 0 ≤ 1/N by positivity) (sq_nonneg y)]

set_option maxHeartbeats 1300000 in
theorem PriceSolution.reg8_face (hs : PriceSolution α h u c)
    (ha : 1 < α) (hlow : (α-1)*(2+8/3*log (2*((positiveSupport u).card:ℝ))) ≤ 1/250)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hm : ∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k)
    (hmin : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u) :
    0.003 < (α-1)*log (u i/u k) := by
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
  have hp : 0 < p := log_pos ((one_lt_div hk).mpr hki)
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
  have hir : NearExtremaRange α (positiveSupport u).card := Or.inl hlow
  have hcut : logGap (gaussianJ u c) (-c j) = p+q := by
    rw [← hsum]
    linarith only [hl,hr]
  have hcontact := hs.reg8_contact ha hir hf hj hjk hki hcut
  have hD : 1 < Λ*gaussianM u c x := hs.reg8_middle ha hir hf hj hjk hki
  have hJ : gaussianJ u c (-x) = u k := by rw [← hck,← hs.mass k hk]
  have hvq := (edge_moments hs.law hi' hj' hne hx hy hbot hr).2
  have hVq : y*gaussianM u c (x+y) ≤ 3*q := by
    exact hvq.trans (reg8_quad_bound (by positivity) hsq)
  have hn' : (1:ℝ) ≤ (positiveSupport u).card := by
    exact_mod_cast (show 1 ≤ (positiveSupport u).card from support_pos hs.law)
  have hlog0 := log_nonneg (show 1 ≤ 2*((positiveSupport u).card:ℝ) by linarith only [hn'])
  have hlog : (α-1)*log (2*((positiveSupport u).card:ℝ)) ≤ 0.004 := by
    linarith only [hlow,hβ]
  have hmax : 1 ≤ ((positiveSupport u).card:ℝ)*(u k*exp p) := by
    rw [← h1]
    have hle (l) (hl : l ∈ positiveSupport u) : u l ≤ u i := by
      by_cases h : l = i
      · rw [h]
      by_cases h' : l = j
      · rw [h']; exact hji.le
      exact (hm l (mem_positiveSupport.mp hl) h h').trans_le hki.le
    have hsum' := Finset.sum_le_sum hle
    rw [sum_positiveSupport hs.law,Finset.sum_const,nsmul_eq_mul] at hsum'
    exact hsum'
  have hcap : (α-1)*(gaussianM u c 0)^2 ≤ 0.004 := by
    linarith only [hlow,mul_le_mul_of_nonneg_left hs.near_endpoint hβ.le]
  have hβ' : α-1 ≤ 0.004 := by
    linarith only [hlow,mul_nonneg hβ.le hlog0]
  exact hs.reg8_tail ha hβ' hl hx hy hk hΛ hp0 hu0 hm1 hJ hcontact hcap hD
    hsq hVq hy' hx' hlog hmax ht

theorem PriceSolution.reg8_obstruction (hs : PriceSolution α h u c)
    (ha : 1 < α) (hlow : (α-1)*(2+8/3*log (2*((positiveSupport u).card:ℝ))) ≤ 1/250)
    (hmin : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u)
    (h3 : 2 < (positiveMasses u).card) :
    ∃ i k, 0 < u k ∧ u k < u i ∧ 0.003 < (α-1)*log (u i/u k) ∧
      ∀ l, l ≠ i → u l ≤ u k := by
  obtain ⟨i,j,k,hj,hjk,hki,hm⟩ :=
    (hs.near_min_shape ha (Or.inl hlow) hmin).labels h3
  exact ⟨i,k,hj.trans hjk,hki,hs.reg8_face ha hlow hj hjk hki hm hmin,by
    intro l hl
    by_cases he : l = j
    · rw [he];exact hjk.le
    by_cases hu : 0 < u l
    · exact (hm l hu hl he).le
    exact (not_lt.mp hu).trans (hj.trans hjk).le⟩

end Selection



