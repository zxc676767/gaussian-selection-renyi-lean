import Anchor11TailScalar
import Anchor11Local

/-! A uniform 7 cap on the lower logarithmic mass gap. -/
noncomputable section
open Real Set Profiles
namespace Selection

variable {n : ℕ} [NeZero n] {u c : Fin n → ℝ} {α h : ℝ} {i j k : Fin n}

set_option maxHeartbeats 3600000 in
theorem PriceSolution.anchor11_long (hs : PriceSolution α h u c)
    (ha : 1 < α) (hu : α ≤ 1.25)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hm : ∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k)
    (hmin : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u) :
    log (u k/u j) < 7 := by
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
  have h9 : q ≤ 9 := (hs.tail11_nine ha hu hj hjk hki hm hmin).le
  have h4 : y ≤ 4 := (hs.cone11_four ha hu hj hjk hki hm hmin).le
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
  obtain ⟨hr',hstat,hc⟩ := hs.anchor11_necessary ha hu hj hjk hki hm hmin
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
    exact fun s hsi => (hs.tail11_regular ha hu hj hjk hki hm hmin).2.1 _ s
      (Ioo_subset_Icc_self hsi)
  have hB := (reg_gaussian hs.law hx hy hβ0 hp hq hl hr hx' hy' hsign).2.1
  rw [hcount,div_one] at hvar
  exact anchor11_long_cancel hy h4 hx hx0 hβ0 hβ4 hp (sub_pos.mpr hD)
    hd hp' hA hB hvar

end Selection
