import LocalCutRank
import StrongShortScale
import MillsVariable

/-! Deficit in the right rectangle estimate for a secant contact.
This test uses only scores, not score derivatives. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace Selection

theorem localCut_deficit {m c k : ℝ → ℝ} {t C : ℝ} (ht : 0 < t)
    (h0 : k 0 = 0) (hk : ∀ s : ℝ, HasDerivAt k (m s) s)
    (hm : ∀ s : ℝ, HasDerivAt m (c s) s)
    (hc : ∀ s ∈ Ioo 0 t, 0 < c s ∧ c s < C) :
    (m t - m 0)^2 < 2*C*(t*m t - k t) := by
  have hd (u : ℝ) := ((hasDerivAt_id' u).const_mul C).sub (hm u)
  have hs : StrictMonoOn (fun u => C*u - m u) (Icc 0 t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s _ => (hd s).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro s hst
    rw [(hd s).deriv,mul_one]
    exact sub_pos.mpr (hc s hst).2
  let F := fun u => 2*C*(u*m u - k u) - (m u - m 0)^2
  have hF (u : ℝ) := ((((hasDerivAt_id' u).mul (hm u)).sub (hk u)).const_mul (2*C)).sub
    (((hm u).sub_const (m 0)).pow 2)
  have hmono : StrictMonoOn F (Icc 0 t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s _ => (hF s).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro s hst
    have h1 := hs (left_mem_Icc.mpr ht.le) (Ioo_subset_Icc_self hst) hst.1
    have h2 := mul_pos (hc s hst).1 (sub_pos.mpr h1)
    rw [(hF s).deriv]
    norm_num
    change 0 < c s * (C*s - m s - (C*0 - m 0)) at h2
    linarith only [h2]
  have h := hmono (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le) ht
  simpa [F,h0,sub_pos] using h

theorem localCut_log {x : ℝ} (hx : 0 < x) : 2*x/(2+x) < log (1+x) := by
  let f := fun u : ℝ => log (1+u) - 2*u/(2+u)
  have hd (u : ℝ) (hu : 0 ≤ u) := (((hasDerivAt_id' u).const_add 1).log
    (show (1:ℝ)+u ≠ 0 by positivity)).sub (((hasDerivAt_id' u).const_mul 2).div
      ((hasDerivAt_id' u).const_add 2) (show (2:ℝ)+u ≠ 0 by positivity))
  have hm : StrictMonoOn f (Icc 0 x) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s hs => (hd s hs.1).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro s hs
    have hp := hs.1
    rw [(hd s hp.le).deriv]
    field_simp
    nlinarith
  have h := hm (left_mem_Icc.mpr hx.le) (right_mem_Icc.mpr hx.le) hx
  simpa [f,sub_pos] using h

theorem localCut_pade {t m C β M g : ℝ} (ht : 0 < t) (hm : 0 < m)
    (hC : 0 < C) (hb : 0 < β) (hg : log (1+β*t*m)/β ≤ g)
    (hd : (m-M)^2 < 2*C*(t*m-g)) :
    (m-M)^2 * (1+β*t*m/2) < C*β*(m*t)^2 := by
  have h := (localCut_log (mul_pos (mul_pos hb ht) hm)).trans_le ((div_le_iff₀ hb).mp hg)
  rw [div_lt_iff₀ (by positivity)] at h
  have h' : 2*(t*m) < g*(2+β*t*m) := by
    apply lt_of_mul_lt_mul_left _ hb.le
    linarith
  linarith only [mul_lt_mul_of_pos_left h' hC,
    mul_lt_mul_of_pos_right hd (show 0 < 1+β*t*m/2 by positivity)]

variable {n : ℕ} {p : Fin n → ℝ}

theorem localCut_L_tangent (a b : ℝ) :
    millsV a * (b-a) ≤ millsL b - millsL a := by
  have h := long_omega_tangent a b
  rw [(gaussianOmega_deriv a).deriv] at h
  unfold millsV millsL
  linarith

theorem localCut_reverse_tangent (p v : Fin n → ℝ) (a y : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t, gaussianReverseSum p v (a+y) ≤ gaussianReverseSum p v t +
      B * (millsL (t-y)-millsL a) := by
  obtain ⟨A,hA,hs⟩ := reverse_sum_tangent p v (a+y)
  have h := millsV_pos a
  refine ⟨A / millsV a,by positivity,?_⟩
  intro t
  have hh : A*(t-(a+y)) ≤ A / millsV a * (millsL (t-y)-millsL a) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ h]
    linarith only [mul_le_mul_of_nonneg_left (localCut_L_tangent a (t-y)) hA]
  linarith only [hs t,hh]

theorem localCut_omega_step (t y a : ℝ) {u : ℝ} (hu : 0 < u) :
    (millsL (t-y)-millsL a)*gaussianOmega (t-y) ≤
      (gaussianOmega (t-(y+u)) - gaussianOmega (t-y))/u - millsL a*gaussianOmega (t-y) := by
  have ht := long_omega_tangent (t-y) (t-(y+u))
  rw [(gaussianOmega_deriv _).deriv] at ht
  rw [le_sub_iff_add_le,le_div_iff₀ hu]
  unfold millsL
  linarith

theorem localCut_order (p v : Fin n → ℝ) {y B a u : ℝ} (hu : 0 < u) (hB : 0 ≤ B)
    (hs : ∀ t, gaussianReverseSum p v (a+y) ≤ gaussianReverseSum p v t +
      B * (millsL (t-y)-millsL a))
    (t : ℝ) :
    (gaussianReverseSum p v (a+y)+B*millsL a) * (gaussianK p v t * gaussianOmega (t-y)) ≤
    gaussianK p v t * gaussianOmega (t-y) * gaussianReverseSum p v t +
    B * ((gaussianK p v t * gaussianOmega (t-(y+u)) -
      gaussianK p v t * gaussianOmega (t-y))/u) := by
  have h₁ := mul_le_mul_of_nonneg_right (hs t) (gaussianJ_kernel_pos p v y t).le
  have hK : 0 ≤ gaussianK p v t := Finset.prod_nonneg fun _ _ => (gaussianPhi_pos _).le
  have h₂ := mul_le_mul_of_nonneg_left (localCut_omega_step t y a hu) (mul_nonneg hB hK)
  simp only [div_eq_mul_inv] at h₂ ⊢
  linarith only [h₁,h₂]

theorem localCut_difference (hp : Law p) (v : Fin n → ℝ) {y B a u : ℝ} (hu : 0 < u) (hB : 0 ≤ B)
    (hs : ∀ t, gaussianReverseSum p v (a+y) ≤ gaussianReverseSum p v t +
      B * (millsL (t-y)-millsL a)) :
    (gaussianReverseSum p v (a+y)+B*millsL a) * gaussianJ p v y ≤
    deriv (gaussianJ p v) y + B * ((gaussianJ p v (y+u) - gaussianJ p v y)/u) := by
  have hi : Integrable (fun t => gaussianK p v t * gaussianOmega (t-y) *
      gaussianReverseSum p v t) :=
    Integrable.of_integral_ne_zero (by rw [← gaussianJ_deriv_sum hp]; exact (gaussianJ_deriv_pos hp v _).ne')
  have h := gaussianJ_kernel_integrable hp v y
  have h' := gaussianJ_kernel_integrable hp v (y+u)
  have hdiff : Integrable (fun t => (gaussianK p v t * gaussianOmega (t-(y+u)) -
      gaussianK p v t * gaussianOmega (t-y))/u) := (h'.sub h).div_const u
  rw [gaussianJ_deriv_sum hp]
  unfold gaussianJ
  rw [← integral_mul_left, ← integral_sub h' h, ← integral_div, ← integral_mul_left,
    ← integral_add hi (hdiff.const_mul B)]
  exact integral_mono (h.const_mul _) (hi.add (hdiff.const_mul B)) (localCut_order p v hu hB hs)

theorem localCut_reverse_bound (hp : Law p) (v : Fin n → ℝ) (x : ℝ) :
    gaussianReverseSum p v (millsX (gaussianM p v x)-x) ≤ gaussianM p v x := by
  let m := gaussianM p v x
  let y := -x
  let a := millsX m
  obtain ⟨B,hB,hs⟩ := localCut_reverse_tangent p v a y
  have hd := (gaussianJ_differentiable hp v y).hasDerivAt.tendsto_slope_zero_right
  have ht := (hd.const_mul B).const_add (deriv (gaussianJ p v) y)
  have hb : (gaussianReverseSum p v (a+y)+B*millsL a) * gaussianJ p v y ≤
      deriv (gaussianJ p v) y + B * deriv (gaussianJ p v) y := by
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [smul_eq_mul,mul_comm u⁻¹,← div_eq_mul_inv]
    exact localCut_difference hp v hu hB hs
  have he : deriv (gaussianJ p v) y = m*gaussianJ p v y :=
    (div_mul_cancel₀ _ (gaussianJ_pos hp v y).ne').symm
  have ha : millsL a = m := millsL_x (gaussianM_pos hp v x)
  rw [he,ha] at hb
  change gaussianReverseSum p v (a+y) ≤ m
  apply le_of_mul_le_mul_right _ (gaussianJ_pos hp v y)
  linarith

theorem localCut_mode_bound (hp : Law p) (v : Fin n → ℝ) (x a : ℝ)
    (ha : millsL a ≤ gaussianReverseSum p v (a-x)) : millsL a ≤ gaussianM p v x := by
  by_contra! h
  have hx := millsL_strict.lt_iff_lt.mp ((millsL_x (gaussianM_pos hp v x)).trans_lt h)
  exact (not_lt_of_ge (localCut_reverse_bound hp v x))
    ((h.trans_le ha).trans (reverse_strict hp v (sub_lt_sub_right hx x)))

variable {v : Fin n → ℝ} {α h : ℝ}

theorem PriceSolution.four_cut (hs : PriceSolution α h p v) (ha : 1 < α)
    (h4 : 3 < (positiveMasses p).card) :
    let m := gaussianM p v
    let J := gaussianJ p v
    let β := α-1
    let C := 1-1/((positiveSupport p).card : ℝ)
    β < 7/17 ∧ ∃ b t : ℝ, t ∈ Ioo 0 b ∧
      secantNumerator (logGap J) m β b = 0 ∧
      IsMinOn (secantNumerator (logGap J) m β) (Icc 0 b) t ∧
      (∀ s ∈ Icc 0 b, ((positiveMasses p).filter fun q => J (-s) ≤ q).card ≤ 3 ∧
        deriv m s < C) ∧
      β*t^2 < 4*C ∧ β*(m t)^2 < C ∧
      (m t < 5 ∧ t < 10 ∨ 5/4 < m t - t) ∧
      deriv m t = β*(m t)^2 ∧
      log (1+β*t*m t)/β ≤ logGap J t ∧
      (m t - m 0)^2 < 2*C*(t*m t - logGap J t) ∧
      (m t - m 0)^2 * (1+β*t*m t/2) < C*β*(m t*t)^2 ∧
      2*(deriv m t)^2 ≤ m t * deriv (deriv m) t ∧
      J (-t) * (m t)^3 * (1-β) * (1-2*β) ≤ deriv (deriv (deriv J)) (-t) ∧
      deriv (deriv (deriv J)) (-t) < shortThirdCap p v (-t) ∧
      shortThirdCap p v (-t) ≤ 297/1000 := by
  dsimp only
  have hb : α-1 < 7/17 := by
    by_contra! hp
    exact (not_le_of_gt h4) ((hs.two_strong (by linarith)).trans (by decide))
  obtain ⟨i,hi,b,hb',hb0,hr,t,ht,hmin,hc,hg,hd⟩ := hs.four_prefix ha h4
  have hn : 2 ≤ (positiveSupport p).card :=
    (show 2 ≤ (positiveMasses p).card by omega).trans Finset.card_image_le
  let C := 1-1/((positiveSupport p).card : ℝ)
  have H (s : ℝ) (hs' : s ∈ Icc 0 b) :
      ((positiveMasses p).filter fun q => gaussianJ p v (-s) ≤ q).card ≤ 3 ∧
        deriv (gaussianM p v) s < C := by
    have hf := (gaussianM_fisher (v := v) (x := -s) hs.law hn hi
      (by linarith [hs'.2,hb'.2])).2
    rw [neg_neg] at hf
    refine ⟨le_trans (Finset.card_le_card ?_) hr,hf⟩
    intro q hq
    obtain ⟨hq',hle⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hq',((gaussianJ_strictMono hs.law v).monotone
      (neg_le_neg hs'.2)).trans hle⟩
  have hu : (α-1)*(gaussianM p v t)^2 < C := hc.symm.trans_lt (H t (Ioo_subset_Icc_self ht)).2
  have h₁ := sub_pos.mpr ha
  have ht' := ht.1
  have hm := gaussianM_pos hs.law v t
  have hC : 0 < C := (mul_pos h₁ (sq_pos_of_pos hm)).trans hu
  have hw := localCut_deficit (C := C) ht' (logGap_zero _ (gaussianJ_pos hs.law v _))
    (gaussianLogGap_deriv hs.law v) (fun s => ((gaussianM_smooth hs.law v).1 s).hasDerivAt)
    (fun s hu' => ⟨gaussianM_deriv_pos hs.law v s,(H s ⟨hu'.1.le,(hu'.2.trans ht.2).le⟩).2⟩)
  have hJ := le_of_not_gt (fun H' =>
    (not_lt_of_ge hd) ((short_contact_iff hs.law v t (α-1) hc).mpr H'))
  refine ⟨hb,b,t,ht,hb0,hmin,H,?_,hu,?_,hc,hg,hw,localCut_pade ht' hm hC h₁ hg hw,hd,hJ,
    gaussianJ_third_cuts hs.law v (-t),short_third_cap_le p v (-t)⟩
  · have hsq := pow_le_pow_left₀ (half_pos ht').le (hs.half_gap t) 2
    change (α-1)*t^2 < 4*C
    linarith only [hu,mul_le_mul_of_nonneg_left hsq h₁.le]
  rcases lt_or_ge (gaussianM p v t) 5 with h|h
  · exact Or.inl ⟨h,by linarith [hs.half_gap t]⟩
  right
  by_contra! hy
  obtain ⟨_,_,_,hv⟩ := hs.price
  have hu' := hc.symm.trans_lt (gaussianM_deriv_lt_one hs.law v t)
  exact (not_lt_of_ge hg) ((gaussian_long_gap hs.law (fun i hi => (hv i hi).1) hs.top t h hy).trans
    (long_contact_conflict ht' hm h₁ hu'))

end Selection
