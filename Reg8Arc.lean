import Reg8Face

/-! Between any two tied prices the secant stays above their common
value. The same comparison controls every final subinterval. -/
noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} {u c : Fin n → ℝ} {α h β x a t s : ℝ}

theorem reg8_arc {k m d : ℝ → ℝ}
    (hk : ∀ t, HasDerivAt k (m t) t) (hm : ∀ t, HasDerivAt m (d t) t)
    (hc : ∀ z, 0 < z → secantNumerator k m β z = 0 → d z < β*(m z)^2)
    (hb : 0 < β) (hx : 0 < x) (_ha : x < a)
    (he : gapSecant k β x = gapSecant k β a) (ht : t ∈ Icc x a) :
    gapSecant k β a ≤ gapSecant k β t := by
  rcases ht.1.eq_or_lt with e|h1
  · rw [← e,he]
  rcases ht.2.eq_or_lt with e|h2
  · rw [e]
  by_contra! hbad
  have ht0 := hx.trans h1
  let N := secantNumerator k m β
  have hd (z : ℝ) (hz : 0 < z) : HasDerivAt (gapSecant k β) (N z/z^2) z :=
    gapSecant_hasDeriv (hk z) β hz
  obtain ⟨r,hr,er⟩ := exists_hasDerivAt_eq_slope (gapSecant k β) (fun z => N z/z^2)
    h1 (fun z hz => (hd z (hx.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun z hz => hd z (hx.trans hz.1))
  obtain ⟨w,hw,ew⟩ := exists_hasDerivAt_eq_slope (gapSecant k β) (fun z => N z/z^2)
    h2 (fun z hz => (hd z (ht0.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun z hz => hd z (ht0.trans hz.1))
  rw [he] at er
  have hr0 := hx.trans hr.1
  have hN : N r ≤ 0 := by
    rw [← div_le_div_iff_of_pos_right (pow_pos hr0 2),zero_div]
    rw [er]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hbad.le) (sub_nonneg.mpr h1.le)
  have hw0 : N w < 0 := by
    apply neg_crossing_strict (hr.2.trans hw.1)
      (fun z _ => (secantNumerator_hasDeriv (hk z) (hm z) β).continuousAt.continuousWithinAt)
      hN
    intro z hz hez
    have hz0 := hr0.trans_le hz.1
    rw [(secantNumerator_hasDeriv (hk z) (hm z) β).deriv]
    exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr (hc z hz0 hez))
  have hh := div_neg_of_neg_of_pos hw0 (pow_pos (ht0.trans hw.1) 2)
  rw [ew] at hh
  exact not_lt.mpr (div_pos (sub_pos.mpr hbad) (sub_pos.mpr h2)).le hh

theorem reg8_last_slope (hu : Law u) (c : Fin n → ℝ) (hs : 0 < s) (a : ℝ) :
    s*gaussianM u c a ≤
      logGap (gaussianJ u c) a - logGap (gaussianJ u c) (a-s) + s^2/2 := by
  have h : -a < -(a-s) := by linarith only [hs]
  have hb := (SharpGap.secRate_bounds hu c h.le).1
  rw [SharpGap.secRate,if_neg h.ne,show -(a-s) - -a = s by ring,
    ← sub_le_iff_le_add,le_div_iff₀ hs,
    log_div (gaussianJ_pos hu c _).ne' (gaussianJ_pos hu c _).ne'] at hb
  unfold logGap gaussianM
  rw [log_div (gaussianJ_pos hu c _).ne' (gaussianJ_pos hu c _).ne',
    log_div (gaussianJ_pos hu c _).ne' (gaussianJ_pos hu c _).ne']
  linarith only [hb]

theorem reg8_last_compare {k : ℝ → ℝ}
    (ha : 0 < a) (hs : s < a) (ht : 0 < t)
    (ha' : gapSecant k β a ≤ gapSecant k β (a-s))
    (ht' : gapSecant k β a = gapSecant k β (a-t)) (ht0 : t < a) :
    t*(exp (β*(k a-k (a-s)))-1) ≤ s*(exp (β*(k a-k (a-t)))-1) := by
  unfold gapSecant at ha' ht'
  rw [div_le_div_iff₀ ha (sub_pos.mpr hs)] at ha'
  rw [div_eq_div_iff ha.ne' (sub_pos.mpr ht0).ne'] at ht'
  have hmul (z : ℝ) : exp (β*(k a-k (a-z))) = exp (β*k a)*exp (-β*k (a-z)) := by
    rw [← exp_add]
    congr 1
    ring
  rw [hmul,hmul]
  have h1 : exp (β*k a)*exp (-β*k a) = 1 := by
    rw [← exp_add,show β*k a+ -β*k a=0 by ring,exp_zero]
  apply le_of_mul_le_mul_left _ ha
  linarith only [mul_le_mul_of_nonneg_left ha' (mul_pos (exp_pos (β*k a)) ht).le,
    congrArg (fun z => exp (β*k a)*s*z) ht',
    congrArg (fun z => t*a*z) h1,congrArg (fun z => s*a*z) h1]

end Selection

