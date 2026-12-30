import Curve10Floor

/-! Bootstrap score lower bounds from the modal second-moment estimate. -/
noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} {p v : Fin n → ℝ} {α h x : ℝ}

theorem curve10_ref_fade {l a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hl : 2.1+b ≤ l) (he : 0.88 ≤ a*b^2) (t : ℝ) :
    1-millsV t ≤ 0.12+a*(millsL t-l)^2 := by
  rcases le_total t 2 with ht|ht
  · have he' : millsL t ≤ 2.1 := by
      have h := millsL_strict.monotone ht
      unfold millsL at h ⊢
      linarith only [h,moment_short_two]
    have hsq := pow_le_pow_left₀ hb.le (show b ≤ l-millsL t by linarith only [hl,he']) 2
    linarith only [he,mul_le_mul_of_nonneg_left hsq ha.le,millsV_pos t]
  have h1 : 0.88 ≤ millsV 2 := by
    have h2 : millsL 2 ≤ 2.1 := by unfold millsL;linarith only [moment_short_two]
    unfold millsV
    linarith only [mul_le_mul moment_short_two.le h2 (millsL_pos _).le (by norm_num)]
  linarith only [h1,moment_v_mono ht,mul_nonneg ha.le (sq_nonneg (millsL t-l))]

theorem curve10_ref_flat (hp : Law p) (hv : ∀ i, 0 < p i → v i ≤ 0)
    (ht : ∃ i, 0 < p i ∧ v i = 0) (hx : 0 ≤ x)
    (hm : 5 ≤ gaussianM p v x) (hy : 5/4 ≤ gaussianM p v x-x)
    (a b k c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hl : 2.1+b+0.7 ≤ gaussianM p v x) (he : 0.88 ≤ a*b^2)
    (hk : k+1/2 ≤ 0.73*(gaussianM p v x-0.7)) (hkc : 1+a ≤ k*c) :
    0.88-c ≤ deriv (gaussianM p v) x := by
  obtain ⟨z,hz0,hz⟩ := gap8_mode ht hx
  obtain ⟨hle,hd⟩ := gap8_five_mode hp hv ht hx hm hy hz0 hz
  have hs := gap8_mid_square (r:=1) (d:=0.73) (k:=k) (by norm_num) (by norm_num)
    hv hz hle (by linarith only [hk,hd])
  have hbs := hs.scale hc.le
  have he' := ((gap8_value_quad hp v x).add ((gap8_value_ell hp v x).scale (-2*millsL z))).add
    (gap8_value hp v x ((millsL z)^2+(0.88-c)))
  have hval := fun hh => Gap8Bound.value hh hp ht hx he'
  have hl' : 2.1+b ≤ millsL z := by linarith only [hl,hd]
  have h := hval (hbs.mono (by
    intro t
    dsimp only [millsQ]
    linarith only [curve10_ref_fade ha hb hl' he t,
      mul_le_mul_of_nonneg_right hkc (sq_nonneg (millsL t-millsL z))]))
  linarith only [h,sq_nonneg (gaussianM p v x-millsL z)]

theorem PriceSolution.curve10_ref_floor (hs : PriceSolution α h p v) (ha : 1 < α)
    (hb : α-1 ≤ 1/70) (hx : 0 < x)
    (hz : secantNumerator (logGap (gaussianJ p v)) (gaussianM p v) (α-1) x = 0) :
    5 ≤ gaussianM p v x ∧ (5/4 ≤ gaussianM p v x-x → 6.14 ≤ gaussianM p v x) := by
  let m := gaussianM p v x
  let β := α-1
  have hm : 0 < m := gaussianM_pos hs.law v _
  have hp : 0 < β := sub_pos.mpr ha
  have hc := hs.short9_amp_critical ha (Or.inl (by linarith only [hb])) x hx hz
  have hstep {a b : ℝ} (ha : 1/70*a^2 ≤ b)
      (hl : b ≤ β*m^2) : a ≤ m := by
    by_contra! hh
    have h₁ := mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ hh hm.le (show (2:ℕ) ≠ 0 by decide)) hp
    change β ≤ 1/70 at hb
    exact not_lt_of_ge ((mul_le_mul_of_nonneg_right hb (sq_nonneg a)).trans (ha.trans hl)) h₁
  have h3 := hs.short9_amp_force (by linarith only [hb]) hx.le hc.le
  have h4 : 4.1 ≤ m := hstep (b := 1/4) (by norm_num)
    ((hs.gap8_quarter hx.le (by linarith only [h3])).trans hc.le)
  have h5 : 5 ≤ m := hstep (b := 5/14) (by norm_num)
    ((hs.gap9_high hx.le h4).trans hc.le)
  refine ⟨h5,fun hd => ?_⟩
  obtain ⟨_,_,_,hv⟩ := hs.price
  have hflat := @curve10_ref_flat n p v x hs.law (fun i hi => (hv i hi).1) hs.top hx.le h5 hd
  change 5 ≤ gaussianM p v x at h5
  have h54 : 5.4 ≤ gaussianM p v x := hstep (b := 0.88-0.46) (by norm_num)
    ((hflat 0.2 2.2 2.63 0.46 (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [h5]) (by norm_num) (by linarith only [h5]) (by norm_num)).trans hc.le)
  have h58 : 5.8 ≤ gaussianM p v x := hstep (b := 0.88-0.395) (by norm_num)
    ((hflat 0.14 2.6 2.93 0.395 (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [h54]) (by norm_num) (by linarith only [h54]) (by norm_num)).trans hc.le)
  have h59 : 5.9 ≤ gaussianM p v x := hstep (b := 0.88-0.35) (by norm_num)
    ((hflat 0.1 3 3.22 0.35 (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [h58]) (by norm_num) (by linarith only [h58]) (by norm_num)).trans hc.le)
  exact hstep (b := 0.54) (by norm_num)
    ((curve10_flat hs.law (fun i hi => (hv i hi).1) hs.top hx.le h59 hd).trans hc.le)

end Selection
