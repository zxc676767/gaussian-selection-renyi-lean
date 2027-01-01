import D16First
import Anchor11Local
import Cone11Four
import Anchor11Tail
import Anchor11Half

noncomputable section
open Real Set Profiles Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace Selection
open SharpGap

variable {n : ℕ} {u c : Fin n → ℝ} {α h : ℝ} {i j k : Fin n}

set_option maxHeartbeats 4500000 in
theorem PriceSolution.d16_anchor11_necessary (hs : PriceSolution α h u c)
    (ha : 1 < α) (hu : α ≤ 1.25)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hm : ∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k)
    (hdia : D16 α u c) :
    let β := α-1
    let p := log (u i/u k)
    let q := log (u k/u j)
    let r := (c k-c j)/(-c k)
    0 < r ∧ 1-exp (-(β*q)) = r*(exp (β*p)-1) ∧
      chordF β q+r^2/chordF β p ≤ (1+r)^2 := by
  letI : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  have hm' := (hs.d16_tail11_regular ha hu hj hjk hki hm hdia).2.1
  have hsign : ∀ s ∈ Ioo 0 (-c k + (c k-c j)), 0 < regMargin (gaussianM u c) (α-1) s := by
    rw [show -c k + (c k-c j) = -c j by ring]
    exact fun s hsi => hm' _ s (Ioo_subset_Icc_self hsi)
  obtain ⟨_,hx,hy,hm1,_,_,_,_,_,_,_,_,Λ,hΛ,hx',hy',_,_,_,ht,_⟩ :=
    hs.d16_curve10_final_variation quad10_closed ha hj hjk hki hm hdia
  have hb := sub_pos.mpr ha
  have hp := log_pos ((one_lt_div (hj.trans hjk)).mpr hki)
  have hq := log_pos ((one_lt_div hj).mpr hjk)
  obtain ⟨_,_,_,hl,hr,_⟩ := hs.d16_triad11_tilt ha hj hjk hki hm hdia
  obtain ⟨hd,_,hbound⟩ := reg_gaussian hs.law hx hy hb hp hq hl hr hx' hy' hsign
  refine ⟨div_pos hy hx,?_,anchor11_retain hm1 (sub_pos.mpr hd) (hbound.trans ht)⟩
  apply mul_left_cancel₀ hΛ.ne'
  rw [← hy',mul_left_comm,← hx',mul_left_comm _ (α-1),div_mul_cancel₀ _ hx.ne']

set_option maxHeartbeats 4500000 in
theorem PriceSolution.d16_cone11_four (hs : PriceSolution α h u c)
    (ha : 1 < α) (hu : α ≤ 1.25)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hm : ∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k)
    (hdia : D16 α u c) :
    c k-c j < 4 := by
  letI : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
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
  obtain ⟨htop,hv⟩ := hs.d16_curve10_final_variation quad10_closed ha hj hjk hki hm hdia
  obtain ⟨_,hwin⟩ := hs.d16_inter11_regular_triad ha (by linarith only [hu]) hj hjk hki hm hdia
  have h9 : q ≤ 9 := (hs.d16_tail11_nine ha hu hj hjk hki hm hdia).le
  by_contra! h4
  change 4 ≤ y at h4
  have hN := hwin.1
  unfold Curve10Variation at hv
  obtain ⟨hx,hy,_,hp0,_,hys,_,_,hv0,_,_,Λ,hL,hx',hy',_,hD,_,hvar,_⟩ := hv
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
  have hcone := cone11_mass hs.law hi hj hk hne hik hjk'
    (by unfold x y;linarith only [htop] : c i = c j+y+x)
    (by unfold y;ring : c k = c j+y)
  rw [← hs.mass j hj,h3] at hcone
  have hS := gaussianM_pos hs.law c x
  change 9/8*x ≤ p at hp0
  change y*gaussianM u c x ≤ q at hys
  have hp2 : p ≤ 2 := hwin.2.1.le
  have hq4 : 4 ≤ q := by
    have hm0 := (edge_trap hs.law hx hl (fun t _ => gaussianM_second_reg8 hs.law c t)).2.1
    have hs0 : 9/8 ≤ gaussianM u c x := by
      apply le_of_mul_le_mul_right _ hx
      exact hp0.trans hm0
    exact le_trans (by norm_num : (4:ℝ) ≤ 4*(9/8)) ((mul_le_mul h4 hs0 (by norm_num) hy.le).trans hys)
  have hp0' : p ≤ 2*x := by
    rcases le_total 1 x with hbig|hbig
    · linarith only [hp2,hbig]
    have ht := (edge_trap hs.law hx hl (fun t _ => gaussianM_second_reg8 hs.law c t)).1
    obtain ⟨_,_,_,hc⟩ := hs.price
    have h0 : gaussianM u c 0 ≤ 1.28 := by
      refine (triad_score_cap_exact hs.law hN (v := c) (fun i hi => (hc i hi).1)).trans ?_
      rw [div_le_iff₀ (by positivity)]
      have h : (1.77:ℝ) < √π := (lt_sqrt (by norm_num)).mpr (by linarith [pi_gt_d2])
      linarith only [h]
    rw [sq] at ht
    calc
      _ ≤ _ := ht
      _ ≤ 1.28*x + x*1/2 := add_le_add (mul_le_mul_of_nonneg_right h0 hx.le)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbig hx.le) (by norm_num))
      _ = (1.28+1/2)*x := by ring
      _ ≤ 2*x := mul_le_mul_of_nonneg_right (by norm_num) hx.le
  have hcut := cone11_compare (cone11_floor hp hp2 hp0' hq4 hk hn.symm) hcone
  obtain ⟨hq7,hyq,hy4,hy2⟩ := cone11_gaps h4 hcut h9
  have hsmall := cone11_narrow hq7 h9 hcut hx hwin.2.2.2.2.2.1
  have hb : u k*exp p-u k ≤ 0.566*x := by
    have hh := inter11_pair_estimate hs.law hi hk (hs.ordered ha hk hki)
    rw [←hs.mass i hi,←hs.mass k hk,h1,htop,hck,zero_sub,neg_neg] at hh
    exact hh
  have hβ' : α-1 ≤ 0.25 := by linarith only [hu]
  have hβ0 := sub_pos.mpr ha
  have hq : 0 < q := by linarith only [hq4]
  obtain ⟨_,hexp⟩ := cone11_ratio hp (show 6 ≤ q by linarith only [hq7]) hx hsmall
    hβ0 hβ' hk hn.symm hb
  have hz := cone11_secant hq7 hyq hx hβ0 hL hexp hx' hy'
  have hvy : y*gaussianM u c (x+y) ≤ q+y^2/3 := by
    rw [hN] at hv0
    push_cast at hv0
    linarith only [hv0]
  have hE : 1.05*((α-1)*y*gaussianM u c (x+y)) ≤ exp ((α-1)*q)-1 := by
    have ht : 1.05*(y*gaussianM u c (x+y)) ≤ 1.82*q := by linarith only [hy2,hvy,hq]
    linarith only [mul_le_mul_of_nonneg_left ht hβ0.le,cone11_grow hz,
      mul_nonneg (sub_nonneg.mpr hz) (mul_pos hβ0 hq).le]
  have hA := cone11_bottom (mul_pos hβ0 hq) (gaussianM_pos hs.law c (x+y)) hS hD hy' hE
  have hfirst := (tail11_first (c := c) hs.law hi' (mem_positiveSupport.mpr hk) hik
    (le_refl (0:ℝ)) hx (by rw [zero_add];exact hck) (q := p) (by
      rw [zero_add,hl,logGap_zero _ (gaussianJ_pos hs.law c _),sub_zero])).2
  rw [zero_add,hN] at hfirst
  push_cast at hfirst
  have hd := tail11_middle hx hp0 hβ0 hL hS (by linarith only [hfirst]) hx'
  have hprefix := hs.inter11_prefix ha hx hy hp0 hl hr hx' hy' hD
  have hpr := inter11_slope hs.law hx hy hl hys
  rw [hcount,div_one] at hvar
  exact cone11_cancel h4 hy4 hx hsmall hq7 h9 hβ0 hβ' hp (sub_pos.mpr hD) hd hpr hA hprefix hvar

set_option maxHeartbeats 4500000 in
theorem PriceSolution.d16_anchor11_long (hs : PriceSolution α h u c)
    (ha : 1 < α) (hu : α ≤ 1.25)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hm : ∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k)
    (hdia : D16 α u c) :
    log (u k/u j) < 7 := by
  letI : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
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
  obtain ⟨htop,hv⟩ := hs.d16_curve10_final_variation quad10_closed ha hj hjk hki hm hdia
  obtain ⟨_,hwin⟩ := hs.d16_inter11_regular_triad ha (by linarith only [hu]) hj hjk hki hm hdia
  have h9 : q ≤ 9 := (hs.d16_tail11_nine ha hu hj hjk hki hm hdia).le
  have h4 : y ≤ 4 := (hs.d16_cone11_four ha hu hj hjk hki hm hdia).le
  by_contra! h7
  change 7 ≤ q at h7
  have hN := hwin.1
  unfold Curve10Variation at hv
  obtain ⟨hx,hy,_,hp0,_,_,_,_,hv0,_,_,Λ,hL,hx',hy',_,hD,_,hvar,_⟩ := hv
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
  have hcone := cone11_mass hs.law hi hj hk hne hik hjk'
    (by unfold x y;linarith only [htop] : c i = c j+y+x)
    (by unfold y;ring : c k = c j+y)
  rw [← hs.mass j hj,h3] at hcone
  have hS := gaussianM_pos hs.law c x
  change 9/8*x ≤ p at hp0
  have hp2 : p ≤ 2 := hwin.2.1.le
  have hb : u k*exp p-u k ≤ 0.566*x := by
    have hh := inter11_pair_estimate hs.law hi hk (hs.ordered ha hk hki)
    rw [←hs.mass i hi,←hs.mass k hk,h1,htop,hck,zero_sub,neg_neg] at hh
    exact hh
  have hβ' : α-1 ≤ 0.25 := by linarith only [hu]
  have hβ4 : α-1 ≤ 1/4 := by linarith only [hu]
  have hβ0 := sub_pos.mpr ha
  have hq : 0 < q := by linarith only [h7]
  obtain ⟨hr',hstat,hc⟩ := hs.d16_anchor11_necessary ha hu hj hjk hki hm hdia
  have hc' := anchor11_chord hβ0 hβ4 hp hq h9 hr' hstat hc
  have hsmall := anchor11_long_p h7 h9 hβ4 hp hc'
  have hx0 : x ≤ 0.1 := by linarith only [hp0,hsmall]
  obtain ⟨_,hexp⟩ := tail11_pair hp (by linarith only [h7] : 6 ≤ q)
    hx hx0 hβ0 hβ' hk hn.symm hb
  have hp' := anchor11_long_pair hβ0 hexp
  have hp0' : p ≤ 2*x := hp'.trans (mul_le_mul_of_nonneg_right (by norm_num) hx.le)
  have hcut := cone11_compare (cone11_floor hp hp2 hp0'
    (by linarith only [h7] : 4 ≤ q) hk hn.symm) hcone
  have hz := anchor11_long_secant h7 hcut hx hβ0 hL hexp hx' hy'
  have hy2 := anchor11_long_y h7 hy h4 hcut
  have hvy : y*gaussianM u c (x+y) ≤ 1.7*q := by
    rw [hN] at hv0
    push_cast at hv0
    linarith only [hv0,hy2]
  have hA := anchor11_long_credit h7 hβ0 hβ4 hz (gaussianM_pos hs.law c (x+y)) hS hD hy' hvy
  have hfirst := (tail11_first (c := c) hs.law hi' (mem_positiveSupport.mpr hk) hik
    (le_refl (0:ℝ)) hx (by rw [zero_add];exact hck) (q := p) (by
      rw [zero_add,hl,logGap_zero _ (gaussianJ_pos hs.law c _),sub_zero])).2
  rw [zero_add,hN] at hfirst
  push_cast at hfirst
  have hd := tail11_middle hx hp0 hβ0 hL hS (by linarith only [hfirst]) hx'
  have hsign : ∀ s ∈ Ioo 0 (x+y), 0 < regMargin (gaussianM u c) (α-1) s := by
    rw [hsum]
    exact fun s hsi => (hs.d16_tail11_regular ha hu hj hjk hki hm hdia).2.1 _ s
      (Ioo_subset_Icc_self hsi)
  have hB := (reg_gaussian hs.law hx hy hβ0 hp hq hl hr hx' hy' hsign).2.1
  rw [hcount,div_one] at hvar
  exact anchor11_long_cancel hy h4 hx hx0 hβ0 hβ4 hp (sub_pos.mpr hD)
    hd hp' hA hB hvar

set_option maxHeartbeats 4500000 in
theorem PriceSolution.d16_anchor11_half (hs : PriceSolution α h u c)
    (ha : 1 < α) (hu : α ≤ 1.25)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hm : ∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k)
    (hdia : D16 α u c) :
    log (u k/u j) < 6.5 := by
  letI : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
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
  obtain ⟨htop,hv⟩ := hs.d16_curve10_final_variation quad10_closed ha hj hjk hki hm hdia
  obtain ⟨_,hwin⟩ := hs.d16_inter11_regular_triad ha (by linarith only [hu]) hj hjk hki hm hdia
  have h7 : q ≤ 7 := (hs.d16_anchor11_long ha hu hj hjk hki hm hdia).le
  have h9 : q ≤ 9 := by linarith only [h7]
  by_contra! h65
  change 6.5 ≤ q at h65
  have hN := hwin.1
  unfold Curve10Variation at hv
  obtain ⟨hx,hy,_,hp0,_,_,_,_,_,_,_,Λ,hL,hx',hy',_,hD,_,hvar,_⟩ := hv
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
  have hcone := cone11_mass hs.law hi hj hk hne hik hjk'
    (by unfold x y;linarith only [htop] : c i = c j+y+x)
    (by unfold y;ring : c k = c j+y)
  rw [← hs.mass j hj,h3] at hcone
  have hS := gaussianM_pos hs.law c x
  change 9/8*x ≤ p at hp0
  have hp2 : p ≤ 2 := hwin.2.1.le
  have hb : u k*exp p-u k ≤ 0.566*x := by
    have hh := inter11_pair_estimate hs.law hi hk (hs.ordered ha hk hki)
    rw [←hs.mass i hi,←hs.mass k hk,h1,htop,hck,zero_sub,neg_neg] at hh
    exact hh
  have hβ' : α-1 ≤ 0.25 := by linarith only [hu]
  have hβ4 : α-1 ≤ 1/4 := by linarith only [hu]
  have hβ0 := sub_pos.mpr ha
  have hq : 0 < q := by linarith only [h65]
  obtain ⟨hr',hstat,hc⟩ := hs.d16_anchor11_necessary ha hu hj hjk hki hm hdia
  have hc' := anchor11_chord hβ0 hβ4 hp hq h9 hr' hstat hc
  have hsmall := anchor11_half_p h65 h7 hβ4 hp hc'
  have hx0 : x ≤ 0.1 := by linarith only [hp0,hsmall]
  obtain ⟨_,hexp⟩ := tail11_pair hp (by linarith only [h65] : 6 ≤ q)
    hx hx0 hβ0 hβ' hk hn.symm hb
  have hp' := anchor11_long_pair hβ0 hexp
  have hp0' : p ≤ 2*x := hp'.trans (mul_le_mul_of_nonneg_right (by norm_num) hx.le)
  have hcut := cone11_compare (cone11_floor hp hp2 hp0'
    (by linarith only [h65] : 4 ≤ q) hk hn.symm) hcone
  have hz := anchor11_half_secant h65 hcut hx hβ0 hL hexp hx' hy'
  have h4 : y ≤ 3.77 := by linarith only [h7,hcut]
  have hsp := anchor11_half_split hs.law hN hi' hj' hne hx hy hbot hr
  have hvy := anchor11_half_shift h65 h7 hy hcut hβ0 hD hy' hsp
  have hA := anchor11_half_credit h65 hβ0 hβ4 hz (gaussianM_pos hs.law c (x+y)) hS hD hy' hvy
  have hfirst := (tail11_first (c := c) hs.law hi' (mem_positiveSupport.mpr hk) hik
    (le_refl (0:ℝ)) hx (by rw [zero_add];exact hck) (q := p) (by
      rw [zero_add,hl,logGap_zero _ (gaussianJ_pos hs.law c _),sub_zero])).2
  rw [zero_add,hN] at hfirst
  push_cast at hfirst
  have hd := tail11_middle hx hp0 hβ0 hL hS (by linarith only [hfirst]) hx'
  have hsign : ∀ s ∈ Ioo 0 (x+y), 0 < regMargin (gaussianM u c) (α-1) s := by
    rw [hsum]
    exact fun s hsi => (hs.d16_tail11_regular ha hu hj hjk hki hm hdia).2.1 _ s
      (Ioo_subset_Icc_self hsi)
  have hB := (reg_gaussian hs.law hx hy hβ0 hp hq hl hr hx' hy' hsign).2.1
  rw [hcount,div_one] at hvar
  exact anchor11_half_cancel hy h4 hx hx0 hβ0 hβ4 hp (sub_pos.mpr hD)
    hd hp' hA hB hvar

end Selection