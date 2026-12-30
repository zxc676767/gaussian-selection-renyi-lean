import RegMicro
import RegFace
import ConeLabels

/-! For three positive labels the very short first interval cannot
coexist with an arbitrarily long second one, also below order 1.1. -/
noncomputable section
open Set Real
namespace Selection

theorem reg_micro_contra {β p q x y S U D A B : ℝ} (hb : 0 < β) (hb' : β ≤ 1/4)
    (hx : 0 < x) (hx' : x ≤ 0.1) (hy : 0 < y) (hq : 16 ≤ q)
    (hU : 0 < U) (hu : U ≤ S) (hs : S ≤ 3) (hyq : y^2 ≤ 4*q)
    (hp : 9/8*x ≤ p) (hU' : U*x ≤ p) (hp' : p ≤ U*x + x^2/2)
    (hpS : p ≤ S*x) (hS : S*x ≤ p + x^2/2)
    (htrap : x*(S+U)-2*p ≤ 740*x^3/6)
    (hD : D*(exp (β*p)-1) = β*x*S) (hB : B = S*exp (β*(-p))/U-D)
    (hF : 50*q^2 ≤ exp ((1-β)*q)*A)
    (hmin : exp ((1-β)*q)*A + (y/x)^2*exp (-((1-β)*p))*B ≤ (1+y/x)^2*(D-1)) :
    False := by
  apply edge_tail_contra hq hx' hyq hs hF
  have hp0 := (mul_pos hU hx).trans_le hU'
  obtain ⟨h₁,h₂⟩ := edge_cancel_difference hb hb' hx hU hu
    (by norm_num : (0:ℝ) ≤ 740) hp hU' hp' hS htrap hD hB
  have h₃ := edge_cancel_weight hb hb' hx hp0 (by norm_num : (0:ℝ) ≤ 740) hpS h₁ h₂
  have ht : exp ((1-β)*q)*A ≤
      (1+2*(y/x))*(D-1) + (y/x)^2*(D-1-exp (-((1-β)*p))*B) := by
    linarith only [hmin]
  refine ht.trans ((add_le_add
    (mul_le_mul_of_nonneg_left h₁ (by positivity))
    (mul_le_mul_of_nonneg_left h₃ (sq_nonneg (y/x)))).trans_eq ?_)
  field_simp
  ring

variable {n : ℕ} [NeZero n] {u c : Fin n → ℝ} {α h : ℝ} {i j k : Fin n}

set_option maxHeartbeats 1200000 in
theorem PriceSolution.reg_micro (hs : PriceSolution α h u c)
    (ha : 1 < α) (hal : α ≤ 1.1)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hm : ∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k)
    (hN : (positiveSupport u).card = 3) (hsmall : -c k ≤ 0.005)
    (hmin : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u) :
    log (u k / u j) < 16 := by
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
  have ht := hs.tangent_defects ha hmin hc' hi' hj' hne (show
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

end Selection
