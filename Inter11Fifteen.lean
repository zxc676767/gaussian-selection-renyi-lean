import Inter11Arc15
import Inter11Slice

noncomputable section
open Real Set Profiles
namespace Selection

theorem inter11_offset15 {x y q : ℝ} (hx : 0 < x) (_hy : 0 < y)
    (hq : 5 ≤ q) (hu : q < 6) (hyq : y^2 ≤ 4*q)
    (he : exp (3*q/4) ≤ 1+y/x*(2+q)) :
    x ≤ 0.78 ∧ 1.67*x ≤ 7-q := by
  have he' : (42:ℝ) ≤ exp 3.75 := by
    have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.718)
      (show (2.718:ℝ) ≤ exp 1 by linarith only [exp_one_gt_d9]) 15
    rw [←exp_nat_mul] at ht
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
    rw [←exp_nat_mul]
    norm_num at ht ⊢
    linarith only [ht]
  have hh : 42*(3*q/4-3.75+1) ≤ 1+y/x*(2+q) := by
    refine le_trans ?_ he
    have ht := mul_le_mul he' (add_one_le_exp (3*q/4-3.75))
      (by linarith only [hq]) (exp_pos _).le
    rwa [←exp_add,show 3.75+(3*q/4-3.75) = 3*q/4 by ring] at ht
  have hy' : y ≤ 0.5*q+2 := by linarith only [hyq,sq_nonneg (y-4)]
  let W := 42*(3*q/4-3.75+1)-1
  have hw : 0 < W := by unfold W;linarith only [hq]
  rw [div_mul_eq_mul_div] at hh
  have hh' := (le_div_iff₀ hx).mp (show W ≤ y*(2+q)/x by unfold W;linarith only [hh])
  have hh'' := hh'.trans (mul_le_mul_of_nonneg_right hy' (show 0 ≤ 2+q by linarith only [hq]))
  have hf := mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hu.le)
  constructor
  · apply le_of_mul_le_mul_left _ hw
    unfold W at hh'' ⊢
    linarith only [hh'',hf,hq,hu]
  apply le_of_mul_le_mul_left _ hw
  unfold W at hh'' ⊢
  linarith only [hh'',hf,hq,hu]

variable {n : ℕ} {u c p : Fin n → ℝ} {α h : ℝ} {i j k : Fin n}

theorem PriceSolution.inter11_gap15 (hs : PriceSolution α h u c)
    (ha : 1 < α) (hr : α-1 ≤ 1/15)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i) (htop : c i = 0)
    (hn : (positiveSupport u).card = 3) :
    7 < log (u i/u k) + log (u k/u j) := by
  obtain ⟨_,_,_,hv⟩ := hs.price
  have h0 : gaussianM u c 0 ≤ 1.28 := by
    refine (triad_score_cap_exact hs.law hn (v := c) (fun i hi => (hv i hi).1)).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have h : (1.77:ℝ) < √π := (lt_sqrt (by norm_num)).mpr (by linarith [pi_gt_d2])
    linarith only [h]
  have hk := hj.trans hjk
  have hi := hk.trans hki
  have hne : i ≠ j := fun h => (hjk.trans hki).ne (congrArg u h.symm)
  obtain ⟨T,η,hf⟩ := hs.affine ha
  have hP : u i = gaussianJ u c 0 := by rw [← htop]; exact hs.mass i hi
  have hkp := hki.trans_eq hP
  have hp := priceGap_pos hf.order hf.mult hk hkp
  have hp' := priceGap_strict hf.order hf.mult (gaussianJ u c 0) hj hjk
  have he := ((hf.stationary k hk).secant hf.order hf.mult hkp).trans
    ((hf.stationary j hj).secant hf.order hf.mult (hjk.trans hkp)).symm
  obtain ⟨t,ht,hz⟩ := localCut_zero (fun t _ => gaussianLogGap_deriv hs.law c t) hp hp' he
  have ht0 := hp.trans ht.1
  have htj := ht.2.trans_eq (hf.price_diff hj)
  have hsum : c j = -(t+(-c j-t)) := by ring
  have hC := profile_fisher_cap hs.law (mem_positiveSupport.mpr hi)
    (mem_positiveSupport.mpr hj) hne hsum
  rw [hn,Nat.cast_ofNat] at hC
  have hm := hs.inter11_contact15 ha hr h0 ht0
    (fun s hs => hC s ⟨hs.1,by linarith only [htj,hs.2]⟩) hz
  have hq : logGap (gaussianJ u c) (-c j) = log (u i/u k) + log (u k/u j) := by
    rw [logGap,neg_neg,← hP,←hs.mass j hj,log_div hi.ne' hj.ne',
      log_div hi.ne' hk.ne',log_div hk.ne' hj.ne']
    ring
  exact (hm.trans_lt (backMap_strict hs.law c htj)).trans_eq hq

variable [NeZero n]

theorem PriceSolution.inter11_fifteen (hs : PriceSolution α h u c)
    (ha : 1 < α) (hr : α-1 ≤ 1/15)
    (hm : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u) :
    (positiveMasses u).card ≤ 2 := by
  by_contra! h3
  obtain ⟨i,j,k,hj,hjk,hki,hmid⟩ :=
    (hs.full10_min_shape ha (hs.full10_window quad10_closed) hm).labels h3
  have hu : α ≤ 1.25 := by linarith only [hr]
  obtain ⟨htop,hv⟩ := hs.curve10_final_variation quad10_closed ha hj hjk hki hmid hm
  obtain ⟨_,hwin⟩ := hs.inter11_regular_triad ha hu hj hjk hki hmid hm
  have hh := hs.inter11_gap15 ha hr hj hjk hki htop hwin.1
  have hq := hs.inter11_six ha (by linarith only [hr]) hj hjk hki hmid hm
  have h74 : 5 ≤ log (u k/u j) := by linarith only [hwin.2.1,hh]
  unfold Curve10Variation at hv
  obtain ⟨hx0,hy,_,_,_,_,_,hyq,_⟩ := hv
  obtain ⟨hx,hx'⟩ := inter11_offset15 hx0 hy h74 hq hyq hwin.2.2.2.2.2.1
  have hk := hj.trans hjk
  have hi := hk.trans hki
  have hl : logGap (gaussianJ u c) (-c k) = log (u i/u k) := by
    rw [logGap,neg_neg,← htop,← hs.mass i hi,← hs.mass k hk]
  have ht := (edge_trap hs.law hx0 hl (fun t _ => gaussianM_second_reg8 hs.law c t)).1
  obtain ⟨_,_,_,hw⟩ := hs.price
  have h0 : gaussianM u c 0 ≤ 1.28 := by
    refine (triad_score_cap_exact hs.law hwin.1 (v := c) (fun i hi => (hw i hi).1)).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have h : (1.77:ℝ) < √π := (lt_sqrt (by norm_num)).mpr (by linarith [pi_gt_d2])
    linarith only [h]
  linarith only [hh,hx',ht,mul_le_mul_of_nonneg_right h0 hx0.le,
    mul_le_mul_of_nonneg_right hx hx0.le]

theorem gaussian_inter11_fifteen_min_two
   (ha : 1 < α) (hr : α-1 ≤ 1/15) (hp : Law p) (he : entropy α p = h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (positiveMasses p).card ≤ 2 ∧ Reg8Candidate h p := by
  have hloc : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport p} p := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact isMinOn_iff.mp hm r ⟨hr.1,hr.2.1⟩
  obtain ⟨c,hs⟩ := curve10_face_solution ha hp he hloc
  have h2 := hs.inter11_fifteen ha hr hloc
  exact ⟨h2,reg8_pattern ha hp he h2 (hs.full10_min_shape ha (hs.full10_window quad10_closed) hloc)⟩

theorem gaussian_inter11_fifteen_min (ha : 1 < α) (hr : α-1 ≤ 1/15) (hp : Law p) (he : entropy α p = h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    ∃ q ∈ reg8List n α h, ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ := by
  obtain ⟨h2,hc⟩ := gaussian_inter11_fifteen_min_two ha hr hp he hm
  obtain ⟨q,hq,σ,eq⟩ := twoList_orbit ha hp he h2
  have hw := hc.perm σ.symm
  rw [eq,show (q ∘ σ) ∘ σ.symm = q by ext i; simp] at hw
  exact ⟨q,⟨hq,hw⟩,σ,eq⟩

theorem gaussian_inter11_fifteen_reduced_iff (ha : 1 < α) (hr : α-1 ≤ 1/15)
    (hh : h ∈ Icc 0 (log n)) :
    IsMinOn gaussianWidth (reg8List n α h) p ↔
      IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p := by
  constructor
  · intro hm
    obtain ⟨r,_,hu,he,_,_,hb⟩ := gaussianWidth_extrema ha hh
    have hu' : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} r :=
      isMinOn_iff.mpr fun q hq => (hb q hq.1 hq.2).1
    obtain ⟨q,hq,σ,eq⟩ := gaussian_inter11_fifteen_min ha hr hu he hu'
    have hw := (congrArg gaussianWidth eq).trans (gaussianWidth_perm q σ)
    refine isMinOn_iff.mpr fun s hs => ?_
    exact (isMinOn_iff.mp hm q hq).trans (hw.symm.trans_le (isMinOn_iff.mp hu' s hs))
  intro hm
  exact isMinOn_iff.mpr fun q hq => isMinOn_iff.mp hm q ⟨hq.1.1,hq.1.2.1⟩

theorem gaussian_inter11_fifteen_orbit_iff (ha : 1 < α) (hr : α-1 ≤ 1/15)
    (hh : h ∈ Icc 0 (log n)) :
    (Law p ∧ entropy α p = h ∧ IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) ↔
      ∃ q ∈ reg8List n α h, IsMinOn gaussianWidth (reg8List n α h) q ∧
        ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ := by
  constructor
  · rintro ⟨hp,he,hm⟩
    obtain ⟨q,hq,σ,eq⟩ := gaussian_inter11_fifteen_min ha hr hp he hm
    have hw := (congrArg gaussianWidth eq).trans (gaussianWidth_perm q σ)
    refine ⟨q,hq,(gaussian_inter11_fifteen_reduced_iff ha hr hh).mpr ?_,σ,eq⟩
    exact isMinOn_iff.mpr fun r h => hw.symm.trans_le (isMinOn_iff.mp hm r h)
  rintro ⟨q,hq,hm,σ,rfl⟩
  have hq' := (gaussian_inter11_fifteen_reduced_iff ha hr hh).mp hm
  exact ⟨law_permute hq.1.1 σ,(entropy_permute α q σ).trans hq.1.2.1,
    isMinOn_iff.mpr fun r h => (gaussianWidth_perm q σ).trans_le (isMinOn_iff.mp hq' r h)⟩

end Selection
