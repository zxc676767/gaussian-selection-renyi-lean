import D16Variation
import D16Region
import Inter11Class

noncomputable section
open Real Set Profiles
namespace Selection

variable {n : ℕ} {u c : Fin n → ℝ} {α h : ℝ} {i j k : Fin n}

set_option maxHeartbeats 4500000 in
theorem PriceSolution.d16_inter11_endpoint (hs : PriceSolution α h u c)
    (ha : 1 < α) (hal : α ≤ 1.1)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hm : ∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k)
    (hdia : D16 α u c)
    (hM : 5 ≤ gaussianM u c (-c j)) (ht : gaussianM u c (-c j)-(-c j) ≤ 5/4) :
    False := by
  letI : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  let p := log (u i/u k)
  let q := log (u k/u j)
  let x := -c k
  let y := c k-c j
  let m := ((middleLabels (positiveSupport u) i j).card:ℝ)
  have hk := hj.trans hjk
  have hi := hk.trans hki
  have hne : i ≠ j := fun e => (hjk.trans hki).ne (congrArg u e.symm)
  have hi' := mem_positiveSupport.mpr hi
  have hj' := mem_positiveSupport.mpr hj
  have hp : 0 < p := log_pos ((one_lt_div hk).mpr hki)
  have hq : 0 < q := log_pos ((one_lt_div hj).mpr hjk)
  obtain ⟨htop,hv⟩ := hs.d16_curve10_final_variation quad10_closed ha hj hjk hki hm hdia
  unfold Curve10Variation at hv
  obtain ⟨hx,hy,hm1,hp0,_,hys,_,hy2,_,_,_,Λ,_,hx',hy',hleft,hD,_,hvar,_⟩ := hv
  change 0 < x at hx
  change 0 < y at hy
  change 1 ≤ m at hm1
  have hck : c k = -x := (neg_neg _).symm
  have hsum : x+y = -c j := by unfold x y; ring
  have hbot : c j = -(x+y) := by rw [hsum,neg_neg]
  rw [←hsum] at hM ht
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
  obtain ⟨T,η,hf⟩ := hs.affine ha
  have heq : gapSecant (logGap (gaussianJ u c)) (α-1) x =
      gapSecant (logGap (gaussianJ u c)) (α-1) (x+y) := by
    have hkp := hki.trans_le (hf.stationary i hi).2.1
    have he := ((hf.stationary k hk).secant hf.order hf.mult hkp).trans
      ((hf.stationary j hj).secant hf.order hf.mult (hjk.trans hkp)).symm
    rw [hf.price_diff hk,hf.price_diff hj,hck,hbot,neg_neg,neg_neg] at he
    exact he
  obtain ⟨hN,hm2,hn3⟩ := inter11_count hi' hj' hne rfl hm1
  have hc := profile_fisher_cap hs.law hi' hj' hne hbot
  rw [hN] at hc
  have hNm : 1 ≤ m+2 := by linarith only [hm1]
  have hA := inter11_factors hm2 (sub_pos.mpr hD) hq (fun W hw =>
    hs.inter11_deficit ha hNm hw hx hy hp hq hM hl hr hx' hy' hD hc heq)
  have hB := inter11_top_defect (gaussianM_pos hs.law c x) (gaussianM_pos hs.law c 0) hleft
  have hprefix := hs.inter11_prefix ha hx hy hp0 hl hr hx' hy' hD
  have hpr := inter11_slope hs.law hx hy hl hys
  obtain ⟨ha',hgap⟩ := nonreg_gaussian_gap hs.law c hx hy hM ht hr
  have hbig (h1 : m = 1) := inter11_large_ratio hs.law hj (hn3 h1)
    (fun l h => (hf.price l h).1) hx hy hbot hM hr hy2
    (fun hh => hs.d16_reg_micro ha hal hj hjk hki hm (hn3 h1) hh hdia)
  have hh := inter11_scalar (sub_pos.mpr ha) (by linarith only [hal]) hp hq hx hy
    (sub_pos.mpr hD) hm2 ha' hgap hpr hB hprefix hbig hA.1 hA.2
  exact (not_lt.mpr hvar) hh

set_option maxHeartbeats 4500000 in
theorem PriceSolution.d16_inter11_regular_triad (hs : PriceSolution α h u c)
    (ha : 1 < α) (hu : α ≤ 1.25)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hm : ∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k)
    (hdia : D16 α u c) :
    1/37 < α-1 ∧ Curve10RegularTriad u c i j k := by
  letI : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  have htop := (hs.d16_curve10_final_variation quad10_closed ha hj hjk hki hm hdia).1
  rcases hs.d16_reg_obstruction ha hu hj hjk hki hm hdia with hf|h
  · obtain ⟨s,hsi,hfail,hcap⟩ := hf
    obtain ⟨_,_,_,hv⟩ := hs.price
    have hp := gaussianM_pos hs.law c s
    have hsq := sq_nonneg ((α-1)*(gaussianM u c s)^2-deriv (gaussianM u c) s)
    unfold regMargin at hfail
    have hms : 5 < gaussianM u c s := by
      by_contra! h
      obtain ⟨ε,hε,he⟩ := low10_margin quad10_closed
      have hh := he hs.law (fun i hi => (hv i hi).1) hs.top hsi.1.le h
      linarith only [hfail,hh,hsq,mul_pos hε hp]
    have hd : gaussianM u c s-s < 5/4 := by
      by_contra! h
      have hh := gap8_five hs.law (fun i hi => (hv i hi).1) hs.top hsi.1.le hms.le h
      linarith only [hfail,hh,hsq]
    have hM := hms.trans (gaussianM_increasing hs.law c hsi.2)
    have hD := (gaussianM_difference hs.law c hsi.2).trans hd
    by_cases hal : 1.1 ≤ α
    · have hhi := (hs.d16_reg_face ha hu hj hjk hki
        hm hdia).2.1
      rcases (hhi hal).2.2.2 with h2|h2
      · exact (hM.not_le h2.le).elim
      exact (hD.not_le h2.le).elim
    exact (hs.d16_inter11_endpoint ha (le_of_not_ge hal) hj hjk hki
      hm hdia hM.le hD.le).elim
  refine ⟨?_,h⟩
  by_contra! h37
  have hgap := (hs.short9_triad ha h37 hj hjk hki htop h.1).1
  linarith only [hgap,h.2.1,h.2.2.2.1]

end Selection