import Reg8Face
import LongClose

/-! Every turning point has a quantitative score margin in a
dimension-uniform low-order regime. This bound applies even at
exponentially small entropy. -/
noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} {u c : Fin n → ℝ} {α h β t : ℝ}

theorem reg8_log_segment {s : ℝ} (hs : 0 < s) (hb : s ≤ 2.14) :
    0.51*s < log (1+s) := by
  have hr : 0 < s*50/107 := by positivity
  have ht := strictConcaveOn_log_Ioi.concaveOn.2
    (show (1:ℝ) ∈ Ioi 0 by norm_num) (show (3.14:ℝ) ∈ Ioi 0 by norm_num)
    (show 0 ≤ 1-s*50/107 by linarith) hr.le (sub_add_cancel 1 (s*50/107))
  simp only [smul_eq_mul,log_one,show (1-s*50/107)*1+s*50/107*3.14 = 1+s by ring] at ht
  have hl : (1.098:ℝ) < log 3.14 := by
    linarith only [long_log_three,log_le_log (by norm_num : (0:ℝ)<3)
      (by norm_num : (3:ℝ) ≤ 3.14)]
  linarith only [ht,mul_lt_mul_of_pos_left hl hr,hs]

theorem reg8_gate_numeric {m U β t : ℝ} (hb : 0 < β) (hb0 : β ≤ 0.000000000001)
    (hu : β*U^2 ≤ 0.000000000001) (hm : 0 < m) (hd : m-t ≤ U)
    (hh : 0.1 ≤ β*m^2) : 1000 ≤ t ∧ U ≤ t/1000 := by
  have h1 : 100000 ≤ m := by
    by_contra! h
    linarith only [mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h hm.le
      (show 2 ≠ 0 by decide)) hb,hb0,hh]
  have h2 : U ≤ m/2000 := by
    by_contra! h
    linarith only [mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h
      (show 0 ≤ m/2000 by positivity) (show 2 ≠ 0 by decide)) hb,hu,hh]
  constructor <;> linarith only [h1,h2,hd]

theorem reg8_tilt_cap {m U t r : ℝ}
    (ht : 1000 ≤ t) (hU : U ≤ t/1000) (hd : m-t ≤ U)
    (hhalf : t/2 ≤ m) (hr : 1 ≤ r) :
    m^2/2 + m*hazardScale (m-t) - (log r-log (1+r)/2) ≤ 0.51*t*m := by
  have hm : 0 < m := by linarith only [ht,hhalf]
  have hr0 : 0 < r := by linarith only [hr]
  have hh := log_le_log (by positivity : 0 < 1+r) (show 1+r ≤ 2*r by linarith)
  rw [log_mul (by norm_num) hr0.ne'] at hh
  have hg : hazardScale (m-t) ≤ (t-m)/2 + 1 + t/2000 := by
    rcases le_total (m-t) 0 with h|h
    · have h' := hazardScale_rise.monotone h
      linarith only [h',ht,hazardScale_zero]
    linarith only [hazardScale_anti.antitone h,hazardScale_zero,hU,hd]
  linarith only [hh,log_nonneg hr,log_two_lt_d9,
    mul_le_mul_of_nonneg_left ht hm.le,mul_le_mul_of_nonneg_left hg hm.le,hhalf,ht]

theorem PriceSolution.reg8_gate (hs : PriceSolution α h u c) (ha : 1 < α)
    (hr : NearExtremaRange α (positiveSupport u).card)
    (hb0 : α-1 ≤ 0.000000000001) (hu : (α-1)*(gaussianM u c 0)^2 ≤ 0.000000000001)
    (ht : 0 < t)
    (hz : secantNumerator (logGap (gaussianJ u c)) (gaussianM u c) (α-1) t = 0) :
    1.07 < (α-1)*(gaussianM u c t)^2 := by
  let m := gaussianM u c t
  let β := α-1
  have hb := sub_pos.mpr ha
  have hh : 0.1 ≤ β*m^2 := by
    have h := (hs.near_curvature ht.le).trans_lt (hs.near_critical ha hr t ht hz)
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

end Selection

