import Tail11Scalar
import Inter11Pair
import Tail11Offset
noncomputable section
open Real Set Profiles
namespace Selection

variable {n : ℕ} [NeZero n] {u c : Fin n → ℝ} {α h : ℝ} {i j k : Fin n}

set_option maxHeartbeats 2400000 in
theorem PriceSolution.tail11_nine (hs : PriceSolution α h u c)
    (ha : 1 < α) (hu : α ≤ 1.25)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hm : ∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k)
    (hmin : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u) :
    log (u k/u j) < 9 := by
  let p := log (u i/u k)
  let q := log (u k/u j)
  let x := -c k
  let y := c k-c j
  have hk := hj.trans hjk
  have hi := hk.trans hki
  have hne : i ≠ j := fun e => (hjk.trans hki).ne (congrArg u e.symm)
  have hik : i ≠ k := fun e => hki.ne (congrArg u e.symm)
  have hjk' : j ≠ k := fun e => hjk.ne (congrArg u e)
  have hi' := mem_positiveSupport.mpr hi
  have hj' := mem_positiveSupport.mpr hj
  obtain ⟨htop,hv⟩ := hs.curve10_final_variation quad10_closed ha hj hjk hki hm hmin
  obtain ⟨_,hwin⟩ := hs.inter11_regular_triad ha (by linarith only [hu]) hj hjk hki hm hmin
  by_contra! h9
  change 9 ≤ q at h9
  have hN := hwin.1
  have hsmall : x ≤ 0.1 := (hwin.2.2.2.2.2.2.resolve_left (not_lt.mpr h9)).le
  unfold Curve10Variation at hv
  obtain ⟨hx,hy,_,hp0,_,hys,_,_,hv0,_,_,Λ,hL,hx',hy',hleft,hD,_,hvar,_⟩ := hv
  change 0 < x at hx
  change 0 < y at hy
  have hck : c k = -x := (neg_neg _).symm
  have hsum : x+y = -c j := by unfold x y; ring
  have hbot : c j = -(x+y) := by rw [hsum,neg_neg]
  have hl : logGap (gaussianJ u c) x = p := by
    unfold logGap
    rw [←htop,←hck,←hs.mass i hi,←hs.mass k hk]
  have hr : logGap (gaussianJ u c) (x+y)-logGap (gaussianJ u c) x = q := by
    rw [logGap,logGap,←hbot,←hck,←hs.mass j hj,←hs.mass k hk,
      log_div (gaussianJ_pos hs.law c _).ne' hj.ne',
      log_div (gaussianJ_pos hs.law c _).ne' hk.ne']
    unfold q
    rw [log_div hk.ne' hj.ne']
    ring
  have hp : 0 < p := log_pos ((one_lt_div hk).mpr hki)
  have h1 : u i = u k * exp p := by
    unfold p
    rw [exp_log (div_pos hi hk),mul_div_cancel₀ _ hk.ne']
  have h3 : u j = u k * exp (-q) := by
    unfold q
    rw [exp_neg,exp_log (div_pos hk hj),inv_div,mul_div_cancel₀ _ hk.ne']
  have h2 : ∀ l ∈ middleLabels (positiveSupport u) i j, u l = u k := by
    intro l hl
    simp only [middleLabels,Finset.mem_erase] at hl
    exact hm l (mem_positiveSupport.mp hl.2.2) hl.2.1 hl.1
  have hcount : ((middleLabels (positiveSupport u) i j).card:ℝ) = 1 := by
    have hg := grouped_diagonal hi' hj' hne (fun _ => 1) 1 1 1 rfl (fun _ _ => rfl) rfl
    simp only [Finset.sum_const,nsmul_eq_mul,hN] at hg
    norm_num at hg
    linarith only [hg]
  have hn := grouped_diagonal hi' hj' hne u (u k*exp p) (u k) (u k*exp (-q)) h1 h2 h3
  rw [sum_positiveSupport hs.law,hcount,one_mul] at hn
  have hcone := inter11_cone hs.law hi hj hk hne hik hjk'
    (by unfold y;linarith only [hck,htop,hx] : c j + y ≤ c i)
    (by unfold y;linarith : c j+y ≤ c k) (by norm_num : (0:ℝ)<1.75)
  rw [← hs.mass j hj,h3] at hcone
  have hb : u k*exp p-u k ≤ 0.566*x := by
    have hh := inter11_pair_estimate hs.law hi hk (hs.ordered ha hk hki)
    rw [←hs.mass i hi,←hs.mass k hk,h1,htop,hck,zero_sub,neg_neg] at hh
    exact hh
  have hq16 : q ≤ 16 := hwin.2.2.2.1.le
  have hβ : 0.1 ≤ α-1 := by
    by_contra! h
    exact (not_lt.mpr h9) (hs.inter11_nine ha (by linarith only [h]) hj hjk hki hm hmin)
  have hβ' : α-1 ≤ 0.25 := by linarith only [hu]
  have hβ0 := sub_pos.mpr ha
  have hq : 0 < q := by linarith only [h9]
  obtain ⟨hb0,hexp⟩ := tail11_pair hp (show 6 ≤ q by linarith only [h9]) hx hsmall
    hβ0 hβ' hk hn.symm hb
  obtain ⟨hcone1,hcone2⟩ := tail11_offset h9 hb0 hcone
  have hz := tail11_secant h9 hcone2 hx hβ0 hL hexp hx' hy'
  have hsquare := tail11_sq h9 hy hcone1 hz (mul_le_mul_of_nonneg_right hβ hq.le)
  have hvy : y*gaussianM u c (x+y) ≤ q+y^2/3 := by
    rw [hN] at hv0
    push_cast at hv0
    linarith only [hv0]
  have hE : 1.03*((α-1)*y*gaussianM u c (x+y)) ≤ exp ((α-1)*q)-1 := by
    linarith only [mul_le_mul_of_nonneg_left hvy hβ0.le,
      mul_le_mul_of_nonneg_left hsquare hβ0.le,tail11_grow hz]
  have hS := gaussianM_pos hs.law c x
  have hA := tail11_bottom (mul_pos hβ0 hq) (gaussianM_pos hs.law c (x+y)) hS hD hy' hE
  have hfirst := (tail11_first (c := c) hs.law hi' (mem_positiveSupport.mpr hk) hik
    (le_refl (0:ℝ)) hx (by rw [zero_add];exact hck) (q := p) (by
      rw [zero_add,hl,logGap_zero _ (gaussianJ_pos hs.law c _),sub_zero])).2
  rw [zero_add,hN] at hfirst
  push_cast at hfirst
  have hd := tail11_middle hx hp0 hβ0 hL hS (by linarith only [hfirst]) hx'
  have hB := inter11_top_defect hS (gaussianM_pos hs.law c 0) hleft
  have hprefix := hs.inter11_prefix ha hx hy hp0 hl hr hx' hy' hD
  have hpr := inter11_slope hs.law hx hy hl hys
  rw [hcount,div_one] at hvar
  have ht := tail11_cancel (div_pos hy hx) hβ0 hβ' hp (sub_pos.mpr hD) hpr hB hprefix hvar
  exact tail11_exclude h9 hq16 hβ' hx hsmall hy hcone2 hd hA ht

end Selection