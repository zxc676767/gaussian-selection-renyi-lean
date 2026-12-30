import Low8Contact

noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} {u c : Fin n → ℝ} {α h T η β x y p q V S r : ℝ} {i j k : Fin n}

theorem unif8_gate_numeric {m U β t : ℝ} (hb : 0 < β) (hb0 : β ≤ 0.000000001)
    (hu : β*U^2 ≤ 0.00002) (hm : 0 < m) (hd : m-t ≤ U)
    (hh : 0.1 ≤ β*m^2) : 1000 ≤ t ∧ U ≤ t/64 := by
  have h1 : 9000 ≤ m := by
    by_contra! h
    linarith only [mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h hm.le
      (show 2 ≠ 0 by decide)) hb,hb0,hh]
  have h2 : U ≤ m/65 := by
    by_contra! h
    linarith only [mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h
      (show 0 ≤ m/65 by positivity) (show 2 ≠ 0 by decide)) hb,hu,hh]
  constructor <;> linarith only [h1,h2,hd]

theorem unif8_tilt_cap {m U t r : ℝ}
    (ht : 1000 ≤ t) (hU : U ≤ t/64) (hd : m-t ≤ U)
    (hhalf : t/2 ≤ m) (hr : 1 ≤ r) :
    m^2/2 + m*hazardScale (m-t) - (log r-log (1+r)/2) ≤ 0.51*t*m := by
  have hm : 0 < m := by linarith only [ht,hhalf]
  have hr0 : 0 < r := by linarith only [hr]
  have hh := log_le_log (by positivity : 0 < 1+r) (show 1+r ≤ 2*r by linarith)
  rw [log_mul (by norm_num) hr0.ne'] at hh
  have hg : hazardScale (m-t) ≤ (t-m)/2 + 1 + t/128 := by
    rcases le_total (m-t) 0 with h|h
    · have h' := hazardScale_rise.monotone h
      linarith only [h',ht,hazardScale_zero]
    linarith only [hazardScale_anti.antitone h,hazardScale_zero,hU,hd]
  linarith only [hh,log_nonneg hr,log_two_lt_d9,
    mul_le_mul_of_nonneg_left ht hm.le,mul_le_mul_of_nonneg_left hg hm.le,hhalf,ht]

theorem PriceSolution.unif8_gate (hs : PriceSolution α h u c) (ha : 1 < α)
    (hr : α-1 ≤ 1/250)
    (hb0 : α-1 ≤ 0.000000001) (hu : (α-1)*(gaussianM u c 0)^2 ≤ 0.00002)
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
  obtain ⟨ht1,hU⟩ := unif8_gate_numeric hb hb0 hu hm hd hh
  let r := m/gaussianOmega (m-t)
  have he : r*gaussianOmega (m-t)=m := div_mul_cancel₀ _ (gaussianOmega_pos _).ne'
  obtain ⟨_,_,_,hv⟩ := hs.price
  obtain ⟨hr',hk⟩ := tilt_power_bound hs.law (fun i hi => (hv i hi).1)
    hs.top (x := t) (by linarith only [ht1]) rfl he
  have hf : t/2 ≤ m := hs.half_gap _
  have hu' := hk.trans (unif8_tilt_cap ht1 hU hd hf hr')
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

theorem PriceSolution.unif8_tie (hs : PriceSolution α h u c)
    (ha : 1 < α) (hr : α-1 ≤ 1/250)
    (hb0 : α-1 ≤ 0.000000001) (hu : (α-1)*(gaussianM u c 0)^2 ≤ 0.00002)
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
  have ht' := hs.unif8_gate ha hr hb0 hu (hx.trans ht.1) hz
  refine ⟨he,ht'.trans_le ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (gaussianM_pos hs.law c _).le
    ((gaussianM_increasing hs.law c) ht.2).le 2) (sub_pos.mpr ha).le

end Selection
