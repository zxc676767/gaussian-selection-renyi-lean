import Curve10RefFloor
import Curve10RefUp
import Curve10RefDown

noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} {u c : Fin n → ℝ} {α h T η x y : ℝ} {i j k : Fin n}

theorem PriceSolution.curve10_ref_peak (hs : PriceSolution α h u c)
    (ha : 1 < α) (hb0 : α-1 ≤ 1/70)
    (hx : 0 < x) (hy : x < y)
    (heq : gapSecant (logGap (gaussianJ u c)) (α-1) x =
      gapSecant (logGap (gaussianJ u c)) (α-1) y)
    (hd : gaussianM u c y-y ≤ 3)
    (hzero : 2.6 ≤ gaussianM u c y-y → gaussianM u c 0 ≤ 3) :
    1.11 < (α-1)*(gaussianM u c y)^2 := by
  let m := gaussianM u c y
  let β := α-1
  have hb : 0 < β := sub_pos.mpr ha
  obtain ⟨t,ht,hz⟩ := localCut_zero (fun t _ => gaussianLogGap_deriv hs.law c t) hx hy heq
  obtain ⟨h9,h13⟩ := hs.curve10_ref_floor ha hb0 (hx.trans ht.1) hz
  have htm : gaussianM u c t < m := gaussianM_increasing hs.law c ht.2
  have hm : 5 ≤ m := h9.trans htm.le
  have hf : 5/4 ≤ m-y → 6.14 ≤ m := by
    intro h₁
    have h₂ : m-y < gaussianM u c t-t := gaussianM_difference hs.law c ht.2
    exact (h13 (h₁.trans h₂.le)).trans htm.le
  change m-y ≤ 3 at hd
  let r := m/gaussianOmega (m-y)
  have he : r*gaussianOmega (m-y)=m := div_mul_cancel₀ _ (gaussianOmega_pos _).ne'
  obtain ⟨_,_,_,hv⟩ := hs.price
  obtain ⟨hr,hk⟩ := tilt_power_bound hs.law (fun i hi => (hv i hi).1)
    hs.top (x := y) (by linarith only [hm,hd]) rfl he
  by_contra! h
  change β*m^2 ≤ 1.11 at h
  have hlt : β*logGap (gaussianJ u c) y < log (1+β*y*m) := by
    rcases le_total m y with hmy|hmy
    · exact curve10_ref_upright hb hb0 hm (hs.half_gap _) hmy h hr hk
    rcases le_total (m-y) 2.6 with h26|h26
    · exact curve10_ref_down hb hb0 hm hmy h26 hf he hr h hk
    have hy0 := hx.trans hy
    have htrap := (edge_trap (c := c) hs.law hy0 rfl
      (fun s _ => gaussianM_second_reg8 hs.law c s)).1
    exact curve10_ref_over hb hb0 hm hy0 h26 h
      (by linarith only [htrap,mul_le_mul_of_nonneg_right (hzero h26) hy0.le])
  have hz' := (single_secant_pair
    (fun t _ => gaussianLogGap_deriv hs.law c t)
    (fun t _ => ((gaussianM_smooth hs.law c).1 t).hasDerivAt)
    (hs.short9_amp_critical ha (Or.inl (by linarith only [hb0]))) hb hx hy heq).2
  unfold secantNumerator at hz'
  rw [neg_mul,exp_neg,inv_mul_eq_div,sub_neg,div_lt_iff₀ (exp_pos _),one_mul] at hz'
  have hl' := exp_lt_exp.mpr hlt
  have hy0 := hx.trans hy
  have hm0 : 0 < m := by linarith only [hm]
  rw [exp_log (show 0 < 1+β*y*m by positivity)] at hl'
  exact not_lt_of_ge hz'.le hl'

variable [NeZero n]

theorem PriceSolution.curve10_ref_ceiling (hs : PriceSolution α h u c)
    (ha : 1 < α) (hb : α-1 ≤ 1/37)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hm : ∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k)
    (hmin : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u)
    (h3 : 2 < (positiveMasses u).card) :
    gaussianM u c (-c j)-(-c j) ≤ 3 ∧
      (2.6 ≤ gaussianM u c (-c j)-(-c j) → gaussianM u c 0 ≤ 3) := by
  obtain ⟨l,hl,s,hsi,hfail,_⟩ := hs.short9_min_obstruction ha (by linarith only [hb]) hmin h3
  have hs' : s < -c j := by
    by_cases he : l = j
    · exact he ▸ hsi.2
    have hlt : u j < u l := by
      by_cases h : l = i
      · rw [h]; exact hjk.trans hki
      rw [hm l hl h he]
      exact hjk
    exact hsi.2.trans (neg_lt_neg (hs.ordered ha hj hlt))
  have ht : gaussianM u c (-c j)-(-c j) < gaussianM u c s-s := gaussianM_difference hs.law c hs'
  have hh (h : 2.6 ≤ gaussianM u c (-c j)-(-c j)) : gaussianM u c s < 3 := by
    by_contra! hmi
    have hd : 13/5 ≤ gaussianM u c s-s := by linarith only [ht,h]
    obtain ⟨_,_,_,hf⟩ := hs.price
    have hv := short9_inner_gap hs.law (fun l hl => (hf l hl).1) hs.top hsi.1.le hmi hd
    unfold regMargin at hfail
    linarith only [hv,hfail,sq_nonneg ((α-1)*(gaussianM u c s)^2-deriv (gaussianM u c) s)]
  constructor
  · by_contra! he
    linarith only [ht,hsi.1,he,hh (by linarith only [he])]
  intro h
  exact ((gaussianM_increasing hs.law c) hsi.1).le.trans (hh h).le

end Selection
