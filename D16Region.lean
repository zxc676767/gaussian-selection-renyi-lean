import D16Edge
import Curve10FinalRegion

noncomputable section
open Real Set
namespace Selection

variable {n : ℕ} {u c : Fin n → ℝ} {α h : ℝ} {i j k : Fin n}

set_option maxHeartbeats 4500000 in
theorem PriceSolution.d16_reg_face (hs : PriceSolution α h u c)
    (ha : 1 < α) (hah : α ≤ 1.25)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hm : ∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k)
    (hdia : D16 α u c) :
    let M := gaussianM u c
    let N := (positiveSupport u).card
    let p := log (u i / u k)
    let q := log (u k / u j)
    let x := -c k
    let y := c k-c j
    (α-1)*(M 0)^2 < 1-1/(N : ℝ) ∧
    (1.1 ≤ α → q < 20 ∧ (N = 3 → q < 16) ∧ -c j < 10 ∧
      (M (-c j) < 5 ∨ 5/4 < M (-c j)-(-c j))) ∧
    (regFailure u c (α-1) (-c j) ∨
      (N = 3 ∧ p < 2 ∧ x < 16/9 ∧ exp (3*q/4) ≤ 1+y/x*(2+q) ∧
       (q < 9 ∨ x < 0.1))) := by
  letI : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  intro M N p q x y
  have hβ : 0 < α-1 := sub_pos.mpr ha
  have hβ' : α-1 ≤ 1/4 := by linarith only [hah]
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
  have hn (h : m < 2) : N = 3 := by
    have hn' : (middleLabels (positiveSupport u) i j).card < 2 := by unfold m at h; exact_mod_cast h
    have hone : (middleLabels (positiveSupport u) i j).card = 1 := by omega
    have hg := grouped_diagonal hi' hj' hne (fun _ => 1) 1 1 1 rfl (fun _ _ => rfl) rfl
    simp only [Finset.sum_const,nsmul_eq_mul,hone] at hg
    norm_num at hg
    exact_mod_cast (show ((positiveSupport u).card : ℝ) = 3 by linarith)
  obtain ⟨T,η,hT,hc⟩ := hs.price
  have hc' : ∀ l ∈ positiveSupport u, c l = η + T*(u l)^(α-1) :=
    fun l h => (hc l (mem_positiveSupport.mp h)).2
  have htop : c i = 0 := by
    obtain ⟨l,hl,hl0⟩ := hs.top
    by_cases he : l = i
    · exact he ▸ hl0
    have hlu : u l < u i := by
      by_cases e : l = j
      · exact e.symm ▸ hji
      exact (hm l hl he e).trans_lt hki
    linarith only [hl0,hs.ordered ha hl hlu,(hc i hi).1]
  have hx : 0 < x := by unfold x; linarith only [htop,hs.ordered ha hk hki]
  have hy : 0 < y := sub_pos.mpr (hs.ordered ha hj hjk)
  have hp : 0 < p := log_pos ((one_lt_div hk).mpr hki)
  have hq : 0 < q := log_pos ((one_lt_div hj).mpr hjk)
  have hsum : x+y = -c j := by unfold x y; ring
  have hck : c k = -x := (neg_neg _).symm
  have hmid : η+T*(u k)^(α-1) = -x := (hc' k hk').symm.trans hck
  have hbot : c j = -(x+y) := by rw [hsum,neg_neg]
  have h2 : ∀ l ∈ middleLabels (positiveSupport u) i j, u l = u k := by
    intro l hl
    simp only [middleLabels,Finset.mem_erase] at hl
    exact hm l (mem_positiveSupport.mp hl.2.2) hl.2.1 hl.1
  have h2' (l) (hl : l ∈ middleLabels (positiveSupport u) i j) : c l = -x := by
    have he := h2 l hl
    simp only [middleLabels,Finset.mem_erase] at hl
    rw [hc' l hl.2.2,he,hmid]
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
  have ht := hs.d16_defects ha hdia hc' hi' hj' hne (show
    ((middleLabels (positiveSupport u) i j).card : ℝ) = m from rfl) hk
    (gaussianM_pos hs.law c x) (gaussianM_pos hs.law c 0) (gaussianM_pos hs.law c (x+y))
    (by linarith only [hm1]) hT hji.ne.symm htang ⟨h1,hU⟩ hS ⟨h3,hV⟩
  refine ⟨?_,?_,?_⟩
  · obtain ⟨s,hs',he⟩ := reg_contact hs.law hp hq hx hy hβ hx' hy' hl hr
    have hb := profile_fisher_cap hs.law hi' hj' hne hbot s (Ioo_subset_Icc_self hs')
    rw [he] at hb
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (gaussianM_pos hs.law c 0).le
        (gaussianM_increasing hs.law c hs'.1).le 2) hβ.le) hb
  · intro hal
    obtain ⟨hg,hV'⟩ := hs.d16_edge_location hal hah hj hjk hki hm hdia
    obtain ⟨hsq',hvq⟩ := edge_moments hs.law hi' hj' hne hx hy hbot hr
    have hsign : m = 1 ∨ 1 ≤ Λ*M x := by
      by_cases hn' : (middleLabels (positiveSupport u) i j).card = 1
      · left; unfold m; exact_mod_cast hn'
      right
      obtain ⟨l,hll,r,hrr,hlr⟩ := Finset.one_lt_card.mp
        (show 1 < (middleLabels (positiveSupport u) i j).card by omega)
      have hw := hs.d16_repeat (k := i) ha
        (show 0 < u l by rw [h2 l hll]; exact hk) hlr ((h2 l hll).trans (h2 r hrr).symm)
        (by rw [h2 l hll]; exact hki) hdia hc'
      rw [(hS l hll).2,h2 l hll,rpow_sub_one hk.ne'] at hw
      unfold Λ M
      convert hw using 1
      field_simp
      ring
    have hxy : (α-1)*p*y ≤ x := by
      have h1' := mul_le_mul_of_nonneg_left (add_one_le_exp ((α-1)*p)) hΛ.le
      have h2' : (α-1)*y ≤ Λ := by
        linarith only [hy',mul_pos hΛ (exp_pos (-((α-1)*q)))]
      apply le_of_mul_le_mul_left _ hβ
      linarith only [mul_le_mul_of_nonneg_right h2' (mul_pos hβ hp).le,hx',h1']
    have hJ : gaussianJ u c (-x) = u k := by rw [← hck,← hs.mass k hk]
    have htest := reg_tail_exclusion (c := c) (q := q) (m := m) (Λ := Λ) hs.law hi' hj' hne hk hp hx hy
      (by linarith only [hal] : 0.1 ≤ α-1) hβ'
    refine ⟨?_,?_,hg,?_⟩
    · by_contra! hu
      have hgen : y*M (x+y) ≤ 3*q := by
        refine hvq.trans ?_
        have hstep := mul_le_of_le_one_left (sq_nonneg y)
          (sub_le_self (1:ℝ) (show 0 ≤ 1/((positiveSupport u).card : ℝ) by positivity))
        refine (add_le_add le_rfl (div_le_div_of_nonneg_right hstep (by norm_num : (0:ℝ) ≤ 2))).trans ?_
        refine (add_le_add le_rfl (div_le_div_of_nonneg_right hsq (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
        ring
      exact htest (by linarith only [hu]) hΛ hx' hy' hxy hl hr hp0 hu0 hsq hsq'
        (Or.inr ⟨hu,hgen⟩) hm1 hsign h2' hJ h1 h2 h3 ht
    · intro hN
      by_contra! hu
      change (positiveSupport u).card = 3 at hN
      rw [hN] at hvq
      norm_num at hvq
      exact htest hu hΛ hx' hy' hxy hl hr hp0 hu0 hsq hsq'
        (Or.inl (hvq.trans (by
          refine (add_le_add le_rfl (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsq (by norm_num : (0:ℝ) ≤ 2/3)) (by norm_num : (0:ℝ) ≤ 2))).trans_eq ?_
          ring))) hm1 hsign h2' hJ h1 h2 h3 ht
    exact or_iff_not_imp_left.mpr fun h => by
      have h5 := le_of_not_gt h
      linarith only [(hV' h5).2,h5]
  rcases reg_alternatives hs.law hp hq hx hy hβ hβ' hΛ hx' hy' hl hr hp0 hsq hm1 ht with h|h
  · rw [hsum] at h
    exact Or.inl h
  exact Or.inr ⟨hn h.1,h.2⟩

set_option maxHeartbeats 4500000 in
theorem PriceSolution.d16_reg_micro (hs : PriceSolution α h u c)
    (ha : 1 < α) (hal : α ≤ 1.1)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hm : ∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k)
    (hN : (positiveSupport u).card = 3) (hsmall : -c k ≤ 0.005)
    (hdia : D16 α u c) :
    log (u k / u j) < 16 := by
  letI : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  let p := log (u i / u k)
  let q := log (u k / u j)
  let x := -c k
  let y := c k-c j
  change q < 16
  by_contra! h16
  change x ≤ 0.005 at hsmall
  have hah : α ≤ 1.25 := by linarith only [hal]
  have hβ : 0 < α-1 := sub_pos.mpr ha
  have hβ' : α-1 ≤ 1/4 := by linarith only [hah]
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
  have hm0 : m = 1 := by
    have hg := grouped_diagonal hi' hj' hne (fun _ => 1) 1 1 1 rfl (fun _ _ => rfl) rfl
    simp only [Finset.sum_const,nsmul_eq_mul,hN] at hg
    norm_num at hg
    unfold m
    linarith only [hg]
  obtain ⟨T,η,hT,hc⟩ := hs.price
  have hc' : ∀ l ∈ positiveSupport u, c l = η + T*(u l)^(α-1) :=
    fun l h => (hc l (mem_positiveSupport.mp h)).2
  have htop : c i = 0 := by
    obtain ⟨l,hl,hl0⟩ := hs.top
    by_cases he : l = i
    · exact he ▸ hl0
    have hlu : u l < u i := by
      by_cases e : l = j
      · exact e.symm ▸ hji
      exact (hm l hl he e).trans_lt hki
    linarith only [hl0,hs.ordered ha hl hlu,(hc i hi).1]
  have hx : 0 < x := by unfold x; linarith only [htop,hs.ordered ha hk hki]
  have hy : 0 < y := sub_pos.mpr (hs.ordered ha hj hjk)
  have hp : 0 < p := log_pos ((one_lt_div hk).mpr hki)
  have hq : 0 < q := log_pos ((one_lt_div hj).mpr hjk)
  have hsum : x+y = -c j := by unfold x y; ring
  have hck : c k = -x := (neg_neg _).symm
  have hmid : η+T*(u k)^(α-1) = -x := (hc' k hk').symm.trans hck
  have hbot : c j = -(x+y) := by rw [hsum,neg_neg]
  have h2 : ∀ l ∈ middleLabels (positiveSupport u) i j, u l = u k := by
    intro l hl
    simp only [middleLabels,Finset.mem_erase] at hl
    exact hm l (mem_positiveSupport.mp hl.2.2) hl.2.1 hl.1
  have h2' (l) (hl : l ∈ middleLabels (positiveSupport u) i j) : c l = -x := by
    have he := h2 l hl
    simp only [middleLabels,Finset.mem_erase] at hl
    rw [hc' l hl.2.2,he,hmid]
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
  have ht := hs.d16_defects ha hdia hc' hi' hj' hne (show
    ((middleLabels (positiveSupport u) i j).card : ℝ) = m from rfl) hk
    (gaussianM_pos hs.law c x) (gaussianM_pos hs.law c 0) (gaussianM_pos hs.law c (x+y))
    (by linarith only [hm0]) hT hji.ne.symm htang ⟨h1,hU⟩ hS ⟨h3,hV⟩
  have hJ : gaussianJ u c (-x) = u k := by rw [← hck,← hs.mass k hk]
  have h0 : gaussianM u c 0 ≤ 1.275 := by
    apply (triad_score_cap_exact hs.law hN (v := c) (fun l hl => (hc l hl).1)).trans
    rw [div_le_iff₀ (by positivity)]
    have hpi : (1.77:ℝ) < √π := (lt_sqrt (by norm_num)).mpr (by linarith [pi_gt_d2])
    linarith only [hpi]
  have hSc : gaussianM u c x ≤ 1.28 := by
    have hd : gaussianM u c x-x ≤ gaussianM u c 0-0 :=
      (gaussianM_difference hs.law c).antitone hx.le
    rw [sub_zero] at hd
    exact (sub_le_iff_le_add.mp hd).trans ((add_le_add h0 hsmall).trans (by norm_num))
  have hp' : p ≤ 1.28*x := by
    have hh := (cone_first hs.law c hx).2
    rw [hl] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hSc hx.le)
  have hpc : p ≤ 0.16 := by linarith only [hp',hsmall]
  have hnorm := grouped_diagonal hi' hj' hne u (u k*exp p) (u k) (u k*exp (-q)) h1 h2 h3
  unfold m at hm0
  rw [sum_positiveSupport hs.law,hm0,one_mul] at hnorm
  have hcone := cone_mass hs.law hi hj hk hne hki'.symm hkj'.symm hy.le
    (by linarith only [hbot,htop,hx] : c j + y ≤ c i)
    (by linarith only [hbot,hck] : c j + y ≤ c k)
  rw [← hs.mass j hj,h3] at hcone
  have hyq := cone_normalized hk hpc h16 hnorm.symm hcone
  have hvq := (edge_moments hs.law hi' hj' hne hx hy hbot hr).2
  rw [hN] at hvq
  norm_num at hvq
  have hyV : y*gaussianM u c (x+y) ≤ 2*q := by
    refine hvq.trans ?_
    calc
      _ = q + y^2/3 := by ring
      _ ≤ q + q := add_le_add le_rfl hyq
      _ = 2*q := by ring
  have hrel : 1-exp (-((α-1)*q)) = y/x*(exp ((α-1)*p)-1) := by
    apply mul_left_cancel₀ hΛ.ne'
    rw [← hy',mul_left_comm,← hx']
    field_simp
    ring
  have hb' : α-1 ≤ 0.1 := by linarith only [hal]
  have hz := reg_micro_order hβ hb' hx hsmall hy hp hp' h16
    (by rw [mul_comm]; exact (div_le_iff₀ (by norm_num : (0:ℝ) < 3)).mp hyq) hrel
  have hs3 : gaussianM u c x ≤ 3 := by linarith only [hSc]
  have hm' := edge_smooth_mass hs.law hi' hj' hne hk (by linarith only [hpc] : p < 0.3)
    hq h2' h1 h2 h3 hs3
  have hsm := edge_smooth hs.law hk hJ hs3 hm'
  obtain ⟨hpu,hps,hsx,htrap⟩ := edge_trap hs.law hx hl hsm
  have he : Λ*gaussianM u c x*(exp ((α-1)*p)-1) = (α-1)*x*gaussianM u c x := by
    rw [hx']
    ring
  have hd := edge_D_lower hβ hβ' hp (by linarith only [hpc]) hps he
  have hF := reg_micro_cost hβ hb' h16 hz.le hy (gaussianM_pos hs.law c x)
    (gaussianM_pos hs.law c (x+y)) hΛ hd hy' hyV
  change m = 1 at hm0
  dsimp only at ht
  rw [hm0,div_one] at ht
  exact reg_micro_contra hβ hβ' hx (by linarith only [hsmall]) hy h16 (gaussianM_pos hs.law c 0)
    ((gaussianM_increasing hs.law c) hx).le hs3 hsq hp0 hu0 hpu hps hsx htrap he rfl hF ht

set_option maxHeartbeats 4500000 in
theorem PriceSolution.d16_reg_obstruction (hs : PriceSolution α h u c)
    (ha : 1 < α) (hah : α ≤ 1.25)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hm : ∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k)
    (hdia : D16 α u c) :
    let N := (positiveSupport u).card
    let p := log (u i / u k)
    let q := log (u k / u j)
    let x := -c k
    let y := c k-c j
    regFailure u c (α-1) (-c j) ∨
      (N = 3 ∧ p < 2 ∧ x < 16/9 ∧ q < 16 ∧ y < 8 ∧
        exp (3*q/4) ≤ 1+y/x*(2+q) ∧ (q < 9 ∨ x < 0.1)) := by
  letI : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  intro N p q x y
  obtain ⟨_,hhi,hres⟩ := hs.d16_reg_face ha hah hj hjk hki hm hdia
  rcases hres with h|⟨hn,hp,hx,he,hwin⟩
  · exact Or.inl h
  right
  have hk := hj.trans hjk
  have hx0 : 0 < x := by
    unfold x
    obtain ⟨_,_,_,hc⟩ := hs.price
    linarith only [hs.ordered ha hk hki,(hc i (hk.trans hki)).1]
  have hy0 : 0 < y := sub_pos.mpr (hs.ordered ha hj hjk)
  have hgap : logGap (gaussianJ u c) (x+y) - logGap (gaussianJ u c) x = q := by
    have hsum : x+y = -c j := by unfold x y; ring
    have hck : -x = c k := neg_neg _
    rw [hsum,logGap,logGap,neg_neg,hck]
    rw [← hs.mass j hj,← hs.mass k hk,log_div (gaussianJ_pos hs.law c _).ne' hj.ne',
      log_div (gaussianJ_pos hs.law c _).ne' hk.ne']
    unfold q
    rw [log_div hk.ne' hj.ne']
    ring
  have hquad := score_gap_quadratic hs hx0 hy0 hgap
  have hq : q < 16 := by
    by_cases hal : 1.1 ≤ α
    · exact (hhi hal).2.1 hn
    by_cases hsmall : x ≤ 0.005
    · exact hs.d16_reg_micro ha (le_of_not_ge hal) hj hjk hki hm hn hsmall hdia
    by_contra! h16
    exact reg_cone_log hx0 hy0 (le_of_not_ge hsmall) hquad he h16
  exact ⟨hn,hp,hx,hq,reg_cone_span hquad hq,he,hwin⟩

end Selection