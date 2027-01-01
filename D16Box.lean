import D16Cone
import Anchor11Six
import Anchor11Final
import Triad12WideClosed

noncomputable section
open Real Set Profiles Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace Selection

variable {n : ℕ} {u c : Fin n → ℝ} {α h : ℝ} {i j k : Fin n}

set_option maxHeartbeats 4500000 in
theorem PriceSolution.d16_anchor11_six (hs : PriceSolution α h u c)
    (ha : 1 < α) (hu : α ≤ 1.25)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hm : ∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k)
    (hdia : D16 α u c) :
    log (u k/u j) < 6 := by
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
  have h65 : q ≤ 6.5 := (hs.d16_anchor11_half ha hu hj hjk hki hm hdia).le
  have h9 : q ≤ 9 := by linarith only [h65]
  by_contra! h6
  change 6 ≤ q at h6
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
  have hq : 0 < q := by linarith only [h6]
  obtain ⟨hr',hstat,hc⟩ := hs.d16_anchor11_necessary ha hu hj hjk hki hm hdia
  have hc' := anchor11_chord hβ0 hβ4 hp hq h9 hr' hstat hc
  have hsmall := anchor11_six_p h6 h65 hβ4 hp hc'
  have hx0 : x ≤ 0.125 := by linarith only [hp0,hsmall]
  obtain ⟨_,hexp⟩ := cone11_ratio hp h6
    hx hx0 hβ0 hβ' hk hn.symm hb
  have hp' := anchor11_long_pair hβ0 hexp
  have hp0' : p ≤ 2*x := hp'.trans (mul_le_mul_of_nonneg_right (by norm_num) hx.le)
  have hcut := cone11_compare (cone11_floor hp hp2 hp0'
    (by linarith only [h6] : 4 ≤ q) hk hn.symm) hcone
  obtain ⟨hL0,hz⟩ := anchor11_six_secant h6 hcut hx hβ0 hL hexp hx' hy'
  have h4 : y ≤ 3.6 := by linarith only [h65,hcut]
  have h2q := anchor11_six_y h6 h65 hy hcut
  have hvy : y*gaussianM u c (x+y) ≤ 5/3*q := by
    rw [hN] at hv0
    push_cast at hv0
    change y*gaussianM u c (x+y) ≤ q+(1-1/3)*y^2/2 at hv0
    refine hv0.trans ?_
    calc
      _ ≤ q+(1-1/3)*(2*q)/2 := by
        exact add_le_add (le_refl q) (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left h2q (by norm_num : (0:ℝ) ≤ 1-1/3))
          (by norm_num : (0:ℝ) ≤ 2))
      _ = _ := by ring
  have hfirst := (tail11_first (c := c) hs.law hi' (mem_positiveSupport.mpr hk) hik
    (le_refl (0:ℝ)) hx (by rw [zero_add];exact hck) (q := p) (by
      rw [zero_add,hl,logGap_zero _ (gaussianJ_pos hs.law c _),sub_zero])).2
  rw [zero_add,hN] at hfirst
  push_cast at hfirst
  have hd := anchor11_six_middle (S := gaussianM u c x) hx hp0 hβ0 h65 hz hL0 (by linarith only [hfirst]) hx'
  have hsign : ∀ s ∈ Ioo 0 (x+y), 0 < regMargin (gaussianM u c) (α-1) s := by
    rw [hsum]
    exact fun s hsi => (hs.d16_tail11_regular ha hu hj hjk hki hm hdia).2.1 _ s
      (Ioo_subset_Icc_self hsi)
  have hsp := fun hu' => anchor11_six_split hs.law hN hi' hj' hne hx hy hbot hβ0 hp
    hD hL hl hr hy' hsign hz hu' h2q
  have hA := anchor11_six_credit h6 hβ0 hβ4 hz (gaussianM_pos hs.law c (x+y)) hS hD hy' hvy hsp
  have hB := (reg_gaussian hs.law hx hy hβ0 hp hq hl hr hx' hy' hsign).2.1
  rw [hcount,div_one] at hvar
  exact anchor11_six_cancel hy h4 hx hx0 hβ0 hβ4 hp (sub_pos.mpr hD)
    hd hp' hA hB hvar
set_option maxHeartbeats 4500000 in
theorem PriceSolution.d16_anchor11_domain (hs : PriceSolution α h u c)
    (ha : 1 < α) (hu : α ≤ 1.25)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hm : ∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k)
    (hdia : D16 α u c) :
    -c j < 4 ∧ log (u k/u j) < 6 ∧ 0.001 < u j ∧
    (21/4 ≤ log (u k/u j) →
      h ∈ Ioo (log 2 + 0.00001) (log 2 + 0.017) ∧ u i < 1.25*u k) := by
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
  have hp : 0 < p := log_pos ((one_lt_div hk).mpr hki)
  have hq : 0 < q := log_pos ((one_lt_div hj).mpr hjk)
  obtain ⟨_,hwin⟩ := hs.d16_inter11_regular_triad ha hu hj hjk hki hm hdia
  have hN := hwin.1
  have h6 : q < 6 := hs.d16_anchor11_six ha hu hj hjk hki hm hdia
  obtain ⟨htop,hx,hy,_,hp0,_,hys,_⟩ :=
    hs.d16_curve10_final_variation quad10_closed ha hj hjk hki hm hdia
  change 0 < x at hx
  change 0 < y at hy
  change 9/8*x ≤ p at hp0
  change y*gaussianM u c x ≤ q at hys
  have h1 : u i = u k * exp p := by
    unfold p
    rw [exp_log (div_pos hi hk),mul_div_cancel₀ _ hk.ne']
  have h3 : u j = u k * exp (-q) := by
    unfold q
    rw [exp_neg,exp_log (div_pos hk hj),inv_div,mul_div_cancel₀ _ hk.ne']
  have hn := sum_positiveSupport hs.law
  rw [anchor11_support hj hjk hki hN,Finset.sum_insert (by simp [hne,hik]),
    Finset.sum_insert (by simp [hjk'.symm]),Finset.sum_singleton,←add_assoc] at hn
  have hn' := hn
  rw [h1,h3] at hn'
  obtain ⟨hr,hstat,hc⟩ := hs.d16_anchor11_necessary ha hu hj hjk hki hm hdia
  have hb := sub_pos.mpr ha
  have hu' : α-1 ≤ 1/4 := by linarith only [hu]
  have h9 : q ≤ 9 := by linarith only [h6]
  have hc' := anchor11_chord hb hu' hp hq h9 hr hstat hc
  have hsmall (h : q ≤ 4) : p + q < 4.5 := anchor11_small_total hu' hp hwin.2.1 h hc'
  have hbig (h : 4 ≤ q) : p < 0.6 := anchor11_wide hu' hp h h6.le hc'
  have hbot : -c j < 4 := by
    rw [show -c j = x+y by unfold x y;ring]
    rcases le_total q 4 with h|h
    · obtain ⟨_,_,_,hl,_⟩ := hs.d16_triad11_tilt ha hj hjk hki hm hdia
      have hv := (edge_trap hs.law hx hl (fun t _ => gaussianM_second_reg8 hs.law c t)).2.1
      have hS : 9/8 ≤ gaussianM u c x := le_of_mul_le_mul_right (hp0.trans hv) hx
      have hm' : y*(9/8) ≤ q := (mul_le_mul_of_nonneg_left hS hy.le).trans hys
      apply lt_of_mul_lt_mul_left _ (by norm_num : (0:ℝ) ≤ 9/8)
      calc
        9/8*(x+y) = 9/8*x+y*(9/8) := by ring
        _ ≤ p+q := add_le_add hp0 hm'
        _ < 4.5 := hsmall h
        _ = 9/8*4 := by norm_num
    have hcone := cone11_mass hs.law hi hj hk hne hik hjk'
      (by unfold x y;linarith only [htop] : c i = c j+y+x)
      (by unfold y;ring : c k = c j+y)
    rw [←hs.mass j hj,h3] at hcone
    exact anchor11_bridge hp (hbig h) hk hq h6 hn' hp0 hcone
  have hg := fun h => anchor11_small_gap hb hu' hp h h9 hr hstat hc
  have ht (h : 21/4 ≤ q) : u i < 1.25*u k :=
    (anchor11_long_mass hj hjk hki hn h (h6.trans (by norm_num)) (hg h)).2
  have hmass : 0.001 < u j := by
    rw [h3]
    exact anchor11_mass_floor hk hp hn' h6 hsmall hbig (fun h => h1.symm.trans_lt (ht h))
  refine ⟨hbot,h6,hmass,?_⟩
  intro he
  have hL := anchor11_entropy ha hu hs.law hj hjk hki hN he (hg he)
  exact ⟨⟨by linarith only [hL,hmass,hs.level],
    hs.level.symm.trans_lt (anchor11_upper ha hu hs.law hj hjk hki hN he)⟩,ht he⟩

set_option maxHeartbeats 4500000 in
theorem PriceSolution.d16_triad12_wide_test (hs : PriceSolution α h u c)
    (hw : Triad12Full) (ha : 1 < α) (hr : α-1 ≤ 0.135)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hm : ∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k)
    (hdia : D16 α u c) : False := by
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
  have hp : 0 < p := log_pos ((one_lt_div hk).mpr hki)
  have hq : 0 < q := log_pos ((one_lt_div hj).mpr hjk)
  have hu : α ≤ 1.25 := by linarith only [hr]
  have hb := sub_pos.mpr ha
  have hu' : α-1 ≤ 1/4 := by linarith only [hr]
  obtain ⟨_,hN,h2,hv,_⟩ := hs.d16_inter11_regular_triad ha hu hj hjk hki hm hdia
  obtain ⟨htop,hx,hy,_,_,_,_,_,_,_,_,_,Λ,hΛ,hx',hy',_,_,_⟩ :=
    hs.d16_curve10_final_variation quad10_closed ha hj hjk hki hm hdia
  obtain ⟨_,h6,hj0,_⟩ := hs.d16_anchor11_domain ha hu hj hjk hki hm hdia
  obtain ⟨_,_,_,hl,hgap,_⟩ := hs.d16_triad11_tilt ha hj hjk hki hm hdia
  have hbot : c j = -(x+y) := by unfold x y; ring
  have hW := hs.triad12_window hw hi hj hne htop hN hbot hj0
  have hlog := triad12_logistic hs.law hx hy hgap hW
  have hR := triad12_secant_right hb hr hq hΛ hy'
  obtain ⟨hr',hstat,hc⟩ := hs.d16_anchor11_necessary ha hu hj hjk hki hm hdia
  have hc' := anchor11_chord hb hu' hp hq (by linarith only [h6]) hr' hstat hc
  have h1 : u i = u k * exp p := by
    unfold p
    rw [exp_log (div_pos hi hk),mul_div_cancel₀ _ hk.ne']
  have h3 : u j = u k * exp (-q) := by
    unfold q
    rw [exp_neg,exp_log (div_pos hk hj),inv_div,mul_div_cancel₀ _ hk.ne']
  have hn := sum_positiveSupport hs.law
  rw [anchor11_support hj hjk hki hN,Finset.sum_insert (by simp [hne,hik]),
    Finset.sum_insert (by simp [hjk'.symm]),Finset.sum_singleton,←add_assoc,h1,h3] at hn
  have hh := inter11_pair_estimate hs.law hi hk (hs.ordered ha hk hki)
  rw [←hs.mass i hi,←hs.mass k hk,h1,htop,zero_sub] at hh
  have hP := hs.triad12_odds_le ha hj hjk hki htop hN h2
  have hsx := gaussianM_pos hs.law c x
  have hL := triad12_secant_left hb hr hp h2 hΛ hx'
  have hz := triad12_reverse hs.law hx hy hl hW
  have hV := triad12_reverse_scalar hx hv hp h2 hP hsx hz
  have hgain := triad12_gain hx hp h2 hΛ hL hV
  obtain ⟨C,hC,hP',hline⟩ := triad12_bands hp h2 hq h6.le hb hr hx hc' hP hk hn hh
  have ht := triad12_shift hq hΛ hC hx hL hR hP'
  exact triad12_boost hy hq h6.le hsx hgain hR hlog hp
    (triad12_line_force hp h2.le hq h6.le hC ht hline)

end Selection