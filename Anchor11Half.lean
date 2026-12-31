import Anchor11Tail
import Anchor11HalfScalar

/-! A uniform 13/2 cap on the lower logarithmic mass gap. -/
noncomputable section
open Real Set Profiles
namespace Selection

variable {n : ℕ} [NeZero n] {u c : Fin n → ℝ} {α h : ℝ} {i j k : Fin n}

omit [NeZero n] in
theorem anchor11_half_split {x y q : ℝ} (hu : Law u) (hN : (positiveSupport u).card = 3)
    (hi : i ∈ positiveSupport u) (hj : j ∈ positiveSupport u) (hne : i ≠ j)
    (hx : 0 < x) (hy : 0 < y) (hcj : c j = -(x+y))
    (hr : logGap (gaussianJ u c) (x+y) - logGap (gaussianJ u c) x = q) :
    3*y/4*gaussianM u c (x+y) ≤ q-y/4*gaussianM u c x+(3*y/4)^2/3 := by
  let K := logGap (gaussianJ u c)
  let M := gaussianM u c
  have hd : ∀ s, HasDerivAt K (M s) s := gaussianLogGap_deriv hu c
  have hxy : x < x+y/4 := by linarith only [hy]
  have hcv : ConvexOn ℝ univ K :=
    MonotoneOn.convexOn_of_deriv
      (convex_univ) (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
      (by intro t ht s hs h; rw [(hd t).deriv,(hd s).deriv]; exact (gaussianM_increasing hu c).monotone h)
  have hS := hcv.le_slope_of_hasDerivAt (mem_univ _) (mem_univ _) hxy (hd x)
  rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hxy)] at hS
  have he : x+y/4+3*y/4 = x+y := by ring
  have hV := (tail11_first (c := c) hu hi hj hne (show 0 ≤ x+y/4 by positivity)
    (show 0 < 3*y/4 by positivity) (by rw [he,hcj]) rfl).2
  rw [he,hN] at hV
  push_cast at hV
  unfold K M at hS
  linarith only [hV,hS,hr]

variable {p q x y β A B d : ℝ}

theorem anchor11_half_cancel (hy0 : 0 < y) (hy : y ≤ 3.77) (hx : 0 < x) (hx' : x ≤ 0.1)
    (hb : 0 < β) (hu : β ≤ 1/4)
    (hp : 0 < p) (hd : 0 < d) (hd' : d ≤ 0.30*x) (hpr : p ≤ 1.16*x)
    (hA : 7.25 ≤ exp ((1-β)*q)*A)
    (hB : d/chordR (β*p) ≤ B)
    (hsecond : exp ((1-β)*q)*A + (y/x)^2*exp (-((1-β)*p))*B ≤ (1+y/x)^2*d) : False := by
  have hr : 0 < y/x := div_pos hy0 hx
  have ht := nonreg_left_small hb (by linarith only [hu]) hp hd hB
  have hprod : p*(y/x) ≤ 4.38 := by
    rw [←mul_div_assoc,div_le_iff₀ hx]
    linarith only [mul_le_mul hpr hy hy0.le (by positivity),hx]
  have hm : exp ((1-β)*q)*A ≤ (1+(y/x)*(2+4.38))*d := by
    linarith only [hsecond,mul_le_mul_of_nonneg_left ht (sq_nonneg (y/x)),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprod hr.le) hd.le]
  have hh := hm.trans (mul_le_mul_of_nonneg_left hd' (by positivity))
  have hid : (1+y/x*(2+4.38))*(0.30*x) = 0.30*(x+y*(2+4.38)) := by
    field_simp
    ring
  rw [hid] at hh
  linarith only [hh,hx',hy,hA]

set_option maxHeartbeats 3600000 in
theorem PriceSolution.anchor11_half (hs : PriceSolution α h u c)
    (ha : 1 < α) (hu : α ≤ 1.25)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hm : ∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k)
    (hmin : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u) :
    log (u k/u j) < 6.5 := by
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
  have h7 : q ≤ 7 := (hs.anchor11_long ha hu hj hjk hki hm hmin).le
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
  obtain ⟨hr',hstat,hc⟩ := hs.anchor11_necessary ha hu hj hjk hki hm hmin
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
    exact fun s hsi => (hs.tail11_regular ha hu hj hjk hki hm hmin).2.1 _ s
      (Ioo_subset_Icc_self hsi)
  have hB := (reg_gaussian hs.law hx hy hβ0 hp hq hl hr hx' hy' hsign).2.1
  rw [hcount,div_one] at hvar
  exact anchor11_half_cancel hy h4 hx hx0 hβ0 hβ4 hp (sub_pos.mpr hD)
    hd hp' hA hB hvar

end Selection
