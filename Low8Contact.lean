import Gap8Obstruction
import Reg8Reduced

noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} {u c : Fin n → ℝ} {α h T η p q x y : ℝ} {i j k : Fin n}

theorem PriceSolution.low8_contact (hs : PriceSolution α h u c)
    (ha : 1 < α) (hr : α-1 ≤ 1/250)
    (hf : AffinePricing (gaussianJ u c) u c (α-1) T η)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hT : logGap (gaussianJ u c) (-c j) = p+q) :
    0.1 < (α-1)*((gaussianM u c 0)^2+2*p+2*q) := by
  have hk := hj.trans hjk
  have hi := hk.trans hki
  have hkp := hki.trans_le (hf.stationary i hi).2.1
  have hp := priceGap_pos hf.order hf.mult hk hkp
  have hp' := priceGap_strict hf.order hf.mult (gaussianJ u c 0) hj hjk
  have he := ((hf.stationary k hk).secant hf.order hf.mult hkp).trans
    ((hf.stationary j hj).secant hf.order hf.mult (hjk.trans hkp)).symm
  obtain ⟨t,ht,hz⟩ := localCut_zero (fun t _ => gaussianLogGap_deriv hs.law c t) hp hp' he
  have ht0 := hp.trans ht.1
  have htj := ht.2.trans_eq (hf.price_diff hj)
  have hc := (hs.near_curvature ht0.le).trans_lt (hs.gap8_all_critical ha hr t ht0 hz)
  have hw := profile_square_growth hs.law ht0 (show (0:ℝ) < 1 by norm_num)
    (fun s _ => gaussianM_deriv_lt_one hs.law c s)
  have hmo : StrictMono (logGap (gaussianJ u c)) := by
    apply strictMono_of_deriv_pos
    intro s
    rw [(gaussianLogGap_deriv hs.law c s).deriv]
    exact gaussianM_pos hs.law c _
  have hg := (hmo htj).trans_eq hT
  linarith only [hc,mul_lt_mul_of_pos_left hw (sub_pos.mpr ha),
    mul_lt_mul_of_pos_left hg (sub_pos.mpr ha)]

theorem PriceSolution.low8_middle (hs : PriceSolution α h u c)
    (ha : 1 < α) (hr : α-1 ≤ 1/250)
    (hf : AffinePricing (gaussianJ u c) u c (α-1) T η)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i) :
    1 < T*(α-1)*(u k)^(α-1)*gaussianM u c (-c k) := by
  have hk := hj.trans hjk
  have hi := hk.trans hki
  have hkp := hki.trans_le (hf.stationary i hi).2.1
  have he := (hs.gap8_all_pair ha hr hf hj hjk hkp).2.1
  rw [hs.near_ratio_eq hf hk,rpow_sub_one hk.ne'] at he
  rw [gaussianM,neg_neg,← hs.mass k hk]
  convert he using 1
  ring

theorem PriceSolution.low8_gate (hs : PriceSolution α h u c) (ha : 1 < α)
    (hr : α-1 ≤ 1/250)
    (hb0 : α-1 ≤ 0.000000000001) (hu : (α-1)*(gaussianM u c 0)^2 ≤ 0.000000000001)
    (ht : 0 < t)
    (hz : secantNumerator (logGap (gaussianJ u c)) (gaussianM u c) (α-1) t = 0) :
    1.07 < (α-1)*(gaussianM u c t)^2 := by
  let m := gaussianM u c t
  let β := α-1
  have hb := sub_pos.mpr ha
  have hh : 0.1 ≤ β*m^2 := by
    have h := (hs.near_curvature ht.le).trans_lt (hs.gap8_all_critical ha hr t ht hz)
    unfold β m
    linarith only [h]
  have hm : 0 < m := gaussianM_pos hs.law c _
  have hd : m-t ≤ gaussianM u c 0 := by
    simpa only [sub_zero] using (gaussianM_difference hs.law c ht).le
  obtain ⟨ht1,hU⟩ := reg8_gate_numeric hb hb0 hu hm hd hh
  let r := m/gaussianOmega (m-t)
  have he : r*gaussianOmega (m-t)=m := div_mul_cancel₀ _ (gaussianOmega_pos _).ne'
  obtain ⟨_,_,_,hv⟩ := hs.price
  obtain ⟨hr',hk⟩ := tilt_power_bound hs.law (fun i hi => (hv i hi).1)
    hs.top (x := t) (by linarith only [ht1]) rfl he
  have hf : t/2 ≤ m := hs.half_gap _
  have hu' := hk.trans (reg8_tilt_cap ht1 hU hd hf hr')
  by_contra! h
  have hs' : β*t*m ≤ 2.14 := by
    change β*m^2 ≤ 1.07 at h
    linarith only [h,mul_le_mul_of_nonneg_left hf (mul_pos hb hm).le]
  have hlog := reg8_log_segment (mul_pos (mul_pos hb ht) hm) hs'
  have hz' : 1+β*t*m = exp (β*logGap (gaussianJ u c) t) := by
    unfold secantNumerator at hz
    rw [neg_mul, exp_neg,inv_mul_eq_div] at hz
    exact (div_eq_one_iff_eq (exp_pos _).ne').mp (sub_eq_zero.mp hz)
  rw [hz',log_exp] at hlog
  change logGap (gaussianJ u c) t ≤ 0.51*t*m at hu'
  change 0 < β at hb
  linarith only [hlog,mul_le_mul_of_nonneg_left hu' hb.le]

theorem PriceSolution.low8_top (hs : PriceSolution α h u c)
    (ha : 1 < α) (hr : α-1 ≤ 1/250)
    (hf : AffinePricing (gaussianJ u c) u c (α-1) T η)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (ht : c i = 0) (hp : u i = u k * exp p) :
    T*(α-1)*(u k)^(α-1)*exp ((α-1)*p)*gaussianM u c 0 ≤ 1 := by
  have hk := hj.trans hjk
  have hi := hk.trans hki
  have hkp := hki.trans_le (hf.stationary i hi).2.1
  have he := (hs.gap8_all_pair ha hr hf hj hjk hkp).2.2
  have htop : gaussianJ u c 0 = u i := by rw [hs.mass i hi,ht]
  rw [htop,hs.near_ratio_eq hf hi,rpow_sub_one hi.ne',ht] at he
  have hpow : (u i)^(α-1) = (u k)^(α-1)*exp ((α-1)*p) := by
    rw [hp,endpoint_power hk]
  rw [gaussianM,neg_zero,htop]
  rw [hpow] at he
  convert he.le using 1
  ring

theorem PriceSolution.low8_tie (hs : PriceSolution α h u c)
    (ha : 1 < α) (hr : α-1 ≤ 1/250)
    (hb0 : α-1 ≤ 0.000000000001) (hu : (α-1)*(gaussianM u c 0)^2 ≤ 0.000000000001)
    (hf : AffinePricing (gaussianJ u c) u c (α-1) T η)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hx : 0 < x) (hy : 0 < y) (hkx : c k = -x) (hjy : c j = -(x+y)) :
    gapSecant (logGap (gaussianJ u c)) (α-1) x =
      gapSecant (logGap (gaussianJ u c)) (α-1) (x+y) ∧
      1.07 < (α-1)*(gaussianM u c (x+y))^2 := by
  have hk := hj.trans hjk
  have hi := hk.trans hki
  have hkp := hki.trans_le (hf.stationary i hi).2.1
  have he := ((hf.stationary k hk).secant hf.order hf.mult hkp).trans
    ((hf.stationary j hj).secant hf.order hf.mult (hjk.trans hkp)).symm
  rw [hf.price_diff hk,hf.price_diff hj,hkx,hjy,neg_neg,neg_neg] at he
  obtain ⟨t,ht,hz⟩ := localCut_zero (fun t _ => gaussianLogGap_deriv hs.law c t)
    hx (lt_add_of_pos_right x hy) he
  have ht' := hs.low8_gate ha hr hb0 hu (hx.trans ht.1) hz
  refine ⟨he,ht'.trans_le ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (gaussianM_pos hs.law c _).le
    ((gaussianM_increasing hs.law c) ht.2).le 2) (sub_pos.mpr ha).le

theorem PriceSolution.low8_jump (hs : PriceSolution α h u c) (ha : 1 < α)
    (hr : α-1 ≤ 1/250)
    (hx : 0 < x) (hy : 0 < y)
    (he : gapSecant (logGap (gaussianJ u c)) (α-1) x =
      gapSecant (logGap (gaussianJ u c)) (α-1) (x+y))
    (hq : logGap (gaussianJ u c) (x+y)-logGap (gaussianJ u c) x = q)
    (hbar : 1.07 < (α-1)*(gaussianM u c (x+y))^2)
    (hzy : 0.005 ≤ (α-1)*y*gaussianM u c (x+y)) :
    0.0001*((α-1)*y*gaussianM u c (x+y)) ≤
      exp ((α-1)*q)-1-(α-1)*y*gaussianM u c (x+y) := by
  have hb := sub_pos.mpr ha
  obtain ⟨s,hsi,hseg⟩ := reg8_jump_segment hs.law c hb hx hy hbar hzy
  have hlt := lt_add_of_pos_right x hy
  have hArc := reg8_arc (gaussianLogGap_deriv hs.law c)
    (fun t => ((gaussianM_smooth hs.law c).1 t).hasDerivAt)
    (hs.gap8_all_critical ha hr) hb hx hlt he
    (show x+y-s ∈ Icc x (x+y) by constructor <;> linarith only [hsi.1,hsi.2])
  have he' := reg8_last_compare (hx.trans hlt) (show s < x+y by linarith only [hx,hsi.2]) hy
    hArc (by rw [add_sub_cancel_right,he]) (by linarith only [hx])
  rw [add_sub_cancel_right,hq] at he'
  apply le_of_mul_le_mul_left _ hsi.1
  linarith only [he',mul_le_mul_of_nonneg_left hseg hy.le]

end Selection
