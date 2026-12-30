import Gap8Cent

/-! Separate one-sided costs for the two increments about the mode. -/
noncomputable section
open Real MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
namespace Selection


theorem gap9_growth {κ : ℝ} (hk : 0 ≤ κ) {f : ℝ → ℝ} (hf : StrictConcaveOn ℝ univ f) (hm : Monotone f)
    (h0 : f 0 = 0) (h3 : 1.5*κ ≤ f 1.5) (r : ℝ) (hr : 0 ≤ r) :
    κ*r ≤ f r * nearH r ∧ f (-r) ≤ -(κ*r) := by
  have hH : 1 ≤ nearH r := by unfold nearH; exact le_add_of_nonneg_right (by positivity)
  have hN : 0 ≤ f r := h0.symm.trans_le (hm hr)
  rcases hr.eq_or_lt with e|hpos
  · subst r
    simp [h0]
  constructor
  · rcases lt_or_ge r 1.5 with hu|hu
    · apply le_trans _ (le_mul_of_one_le_right hN hH)
      have h := hf.secant_strict_mono (mem_univ 0) (mem_univ r) (mem_univ 1.5)
        hpos.ne' (by norm_num) hu
      rw [h0,sub_zero,sub_zero,sub_zero,sub_zero,div_lt_div_iff₀ (by norm_num) hpos] at h
      linarith only [h,hr,mul_le_mul_of_nonneg_right h3 hr]
    have h := mul_le_mul_of_nonneg_right (h3.trans (hm hu)) (nearH_pos r).le
    unfold nearH at h ⊢
    linear_combination h + (1/6)*mul_nonneg hk (sq_nonneg (r-3))
  have hneg := neg_lt_zero.mpr hpos
  have h := hf.slope_anti_adjacent (mem_univ (-r)) (mem_univ 1.5) hneg (by norm_num)
  rw [h0,sub_zero,sub_zero,zero_sub,zero_sub,neg_neg,div_lt_div_iff₀ (by norm_num) hpos] at h
  linarith only [h,hr,mul_le_mul_of_nonneg_right h3 hr]

theorem gap9_left_growth {κ : ℝ} (hk : 0 ≤ κ) (z : ℝ)
    (hcut : 1.5*κ ≤ millsL z - millsL (z-1.5)) (r : ℝ) (hr : 0 ≤ r) :
    κ*r ≤ (millsL z - millsL (z-r))*nearH r ∧
    (millsL z - millsL (z- -r)) ≤ -(κ*r) := by
  let f := fun u => millsL z - millsL (z-u)
  have hd (u : ℝ) : HasDerivAt f (millsV (z-u)) u := by
    simpa only [f,Function.comp_def,mul_neg,mul_one,neg_neg] using
      (((millsL_deriv (z-u)).comp u ((hasDerivAt_id' u).const_sub z)).const_sub (millsL z))
  have hV : StrictMono millsV := strictMono_of_deriv_pos fun t => by
    rw [(millsV_deriv t).deriv]
    exact mul_pos (gaussianOmega_pos _) (millsQ_pos _)
  have hA : StrictAnti (deriv f) := by
    intro a b hab
    rw [(hd a).deriv,(hd b).deriv]
    exact hV (sub_lt_sub_left hab z)
  apply gap9_growth hk (f := f)
    (hA.strictConcaveOn_univ_of_deriv (continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt))
    (fun _ _ h => sub_le_sub_left (millsL_strict.monotone (sub_le_sub_left h z)) _)
    (by simp [f]) _ r hr
  exact hcut

theorem gap9_right_growth {κ : ℝ} (hk : 0 ≤ κ) (z : ℝ)
    (hcut : 1.5*κ ≤ gaussianOmega z - gaussianOmega (z+1.5)) (r : ℝ) (hr : 0 ≤ r) :
    κ*r ≤ (gaussianOmega z - gaussianOmega (z+r))*nearH r ∧
    (gaussianOmega z - gaussianOmega (z+ -r)) ≤ -(κ*r) := by
  let f := fun u => gaussianOmega z - gaussianOmega (z+u)
  have hd (u : ℝ) : HasDerivAt f (-deriv gaussianOmega (z+u)) u := by
    simpa only [f,Function.comp_def,mul_one] using
      (((gaussianOmega_deriv (z+u)).differentiableAt.hasDerivAt.comp u
        ((hasDerivAt_id' u).const_add z)).const_sub (gaussianOmega z))
  have hA : StrictAnti (deriv f) := by
    intro a b hab
    rw [(hd a).deriv,(hd b).deriv]
    exact strong_w_strict (show z+a < z+b by linarith)
  apply gap9_growth hk (f := f)
    (hA.strictConcaveOn_univ_of_deriv (continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt))
    (fun a b h => sub_le_sub_left (gaussianOmega_strictAnti.antitone (show z+a ≤ z+b by linarith)) _)
    (by simp [f]) _ r hr
  exact hcut


theorem gap9_low_chord {z w : ℝ} (hz : 1.5 ≤ millsL z) (he : millsL z = gaussianOmega w) :
    1.5*0.45 ≤ millsL z-millsL (z-1.5) ∧
    1.5*0.45 ≤ gaussianOmega w-gaussianOmega (w+1.5) := by
  constructor
  · rcases le_total z 1.5 with h|h
    · have hm := millsL_strict.monotone (sub_nonpos.mpr h)
      change millsL (z-1.5) ≤ 0 + gaussianOmega 0 at hm
      linarith only [hz,hm,strong_omega_zero.2]
    have hm := gaussianOmega_strictAnti.antitone (sub_nonneg.mpr h)
    unfold millsL
    linarith only [hm,gaussianOmega_pos z,strong_omega_zero.2]
  rcases le_total 0 (w+1.5) with h|h
  · linarith only [hz,he,gaussianOmega_strictAnti.antitone h,strong_omega_zero.2]
  have hm := millsL_strict.monotone h
  have hp := millsL_pos w
  unfold millsL at hm hp
  linarith only [hm,hp,strong_omega_zero.2]

theorem gap9_reverse_drop : 1.5*0.82 ≤ gaussianOmega (-2.75)-gaussianOmega (-1.25) := by
  have hl : 3.04 ≤ gaussianOmega (-2.75) := by
    by_contra! hbad
    have h := millsQ_pos (-2.75)
    unfold millsQ millsV at h
    have hu : millsL (-2.75) ≤ 0.29 := by unfold millsL; linarith only [hbad]
    linarith only [h,pow_le_pow_left₀ (millsL_pos _).le hu 2,
      mul_le_mul hu hbad.le (gaussianOmega_pos _).le (by norm_num)]
  have hu : gaussianOmega (-1.25) ≤ 1.805 := by
    by_contra! hbad
    have h := millsV_pos (-1.25)
    unfold millsV at h
    have h' : 0.555 ≤ millsL (-1.25) := by unfold millsL; linarith only [hbad]
    linarith only [h,mul_le_mul h' hbad.le (by norm_num) (millsL_pos _).le]
  linarith only [hl,hu]

theorem gap9_high_chord {z w : ℝ} (hz : 3.1 ≤ millsL z) (he : millsL z = gaussianOmega w) :
    1.5*0.9 ≤ millsL z-millsL (z-1.5) ∧
    1.5*0.82 ≤ gaussianOmega w-gaussianOmega (w+1.5) := by
  constructor
  · have hz3 : 3 ≤ z := by
      by_contra! hbad
      have hl := millsL_strict hbad
      unfold millsL at hl hz
      linarith only [hl,hz,moment_short_two,gaussianOmega_strictAnti.antitone (show (2:ℝ) ≤ 3 by norm_num)]
    have hw := gaussianOmega_strictAnti.antitone (show 3/2 ≤ z-1.5 by linarith)
    unfold millsL
    linarith only [hw,moment_short_three_halves,gaussianOmega_pos z]
  have hw : w ≤ -2.75 := by
    have hv := millsV_pos w
    unfold millsV at hv
    have hl := mul_le_mul_of_nonneg_left (hz.trans_eq he) (millsL_pos w).le
    have hh : millsL w ≤ 0.35 := by linarith only [hv,hl]
    unfold millsL at hh
    linarith only [hh,hz,he]
  have hi := near_omega_inc (show (0:ℝ) ≤ 1.5 by norm_num) hw
  dsimp only at hi
  rw [show (-2.75:ℝ)+1.5 = -1.25 by norm_num] at hi
  linarith only [hi,gap9_reverse_drop]




theorem gap9_chord_combine {a b r c d C : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hk : c+d+1/3 ≤ C*c*d) (hr : 0 ≤ r) (ha : c*r ≤ a) (hb : d*r ≤ b*nearH r) :
    r^2/3+r*(a+b) ≤ C*a*b*nearH r := by
  have ha0 := (mul_nonneg hc.le hr).trans ha
  have hb0 : 0 ≤ b := by
    by_contra! hn
    exact not_lt_of_ge ((mul_nonneg hd.le hr).trans hb)
      (mul_neg_of_neg_of_pos hn (nearH_pos r))
  have hH : 1 ≤ nearH r := by unfold nearH; exact le_add_of_nonneg_right (by positivity)
  have ha' := ha.trans (le_mul_of_one_le_right ha0 hH)
  apply le_of_mul_le_mul_left _ (mul_pos hc hd)
  linear_combination (1/3)*mul_le_mul ha hb (mul_nonneg hd.le hr) ha0 +
    mul_le_mul_of_nonneg_left ha' (mul_nonneg hd.le hb0) +
    mul_le_mul_of_nonneg_left hb (mul_nonneg hc.le ha0) +
    mul_le_mul_of_nonneg_right hk (mul_nonneg (mul_nonneg ha0 hb0) (nearH_pos r).le)

variable {c d C K : ℝ}

def Gap9Chords (K c d : ℝ) : Prop :=
  ∀ {z w : ℝ}, K ≤ millsL z → millsL z = gaussianOmega w →
    1.5*c ≤ millsL z-millsL (z-1.5) ∧ 1.5*d ≤ gaussianOmega w-gaussianOmega (w+1.5)

theorem gap9_increment (hc : 0 < c) (hd : 0 < d) (hk : c+d+1/3 ≤ C*c*d)
    (hf : Gap9Chords K c d) (s z r : ℝ) (hz : K ≤ millsL z)
    (he : millsL z = gaussianOmega (z-s)) :
    let a := millsL (z+r) - millsL z
    let b := gaussianOmega (z-s) - gaussianOmega (z+r-s)
    r^2/3+r*(a+b) ≤ C*a*b*nearH r := by
  obtain ⟨h1,h2⟩ := hf hz he
  dsimp only
  rw [show z+r-s = z-s+r by ring]
  rcases le_total 0 r with hr|hr
  · have hl := (gap9_left_growth hc.le z h1 r hr).2
    rw [sub_neg_eq_add] at hl
    have hR := (gap9_right_growth hd.le (z-s) h2 r hr).1
    exact gap9_chord_combine hc hd hk hr (by linarith only [hl]) hR
  have hr' := neg_nonneg.mpr hr
  have hl := (gap9_left_growth hc.le z h1 (-r) hr').1
  rw [sub_neg_eq_add] at hl
  have hR := (gap9_right_growth hd.le (z-s) h2 (-r) hr').2
  rw [neg_neg] at hR
  have hu := gap9_chord_combine (a := -(gaussianOmega (z-s)-gaussianOmega (z-s+r))) hd hc
    (show d+c+1/3 ≤ C*d*c by linarith only [hk]) hr' (by linarith only [hR]) hl
  rw [show nearH (-r) = nearH r from by simp [nearH]] at hu
  linear_combination hu

theorem gap9_stein_algebra {a b r : ℝ}
    (hu : r^2/3+r*(a+b) ≤ C*a*b*nearH r) :
    1 ≤ C*a*b + nearSteinD r - (a+b)*nearStein r := by
  have h := nearH_pos r
  have hv : (1-nearSteinD r)*nearH r ≤ r^2/3 := by
    apply le_of_mul_le_mul_right _ h
    rw [mul_assoc,← sq,sub_mul,nearSteinD,div_mul_cancel₀ _ (sq_pos_of_pos h).ne']
    unfold nearH
    linarith only [sq_nonneg (r^2)]
  apply le_of_mul_le_mul_right _ h
  rw [sub_mul,mul_assoc (a+b),nearStein,div_mul_cancel₀ _ h.ne']
  linarith only [hu,hv]

theorem gap9_stein_point (hc : 0 < c) (hd : 0 < d) (hk : c+d+1/3 ≤ C*c*d)
    (hf : Gap9Chords K c d) (s z t : ℝ) (hz : K ≤ millsL z)
    (he : millsL z = gaussianOmega (z-s)) :
    1 ≤ C*nearProduct s (millsL z) t + nearSteinD (t-z) +
      (gaussianOmega (t-s) - millsL t)*nearStein (t-z) := by
  have h := gap9_increment hc hd hk hf s z (t-z) hz he
  dsimp only at h
  rw [show z+(t-z) = t by ring] at h
  have hu := gap9_stein_algebra h
  rw [← he] at hu
  unfold nearProduct
  linarith only [hu]

theorem gap9_single_floor (hc : 0 < c) (hd : 0 < d) (hk : c+d+1/3 ≤ C*c*d)
    (hf : Gap9Chords K c d) (hC : 0 ≤ C) {s : ℝ} (hs : 0 ≤ s)
    (hm : K+1 ≤ gaussianM (nearUniform 1) 0 s) :
    1 ≤ C*deriv (gaussianM (nearUniform 1) 0) s := by
  obtain ⟨z,_,he⟩ := near_mode hs
  have hp := nearUniform_law (show 0 < 1 by decide)
  have ht : ∃ i, 0 < nearUniform 1 i ∧ (0 : Fin 1 → ℝ) i = 0 :=
    ⟨0,nearUniform_pos (show 0 < 1 by decide) _,rfl⟩
  have hu : gaussianReverseSum (nearUniform 1) 0 (z-s) = millsL z := by
    have hf' : positiveSupport (nearUniform 1) = Finset.univ := by
      ext i
      exact iff_of_true (mem_positiveSupport.mpr (nearUniform_pos (show 0 < 1 by decide) i))
        (Finset.mem_univ i)
    rw [gaussianReverseSum,hf',he]
    simp
  have hl : K ≤ millsL z := by
    linarith only [hm,gap8_distance_one hp ht hs hu]
  let A := fun t => nearStein (t-z)
  let D := fun t => nearSteinD (t-z)
  let G := fun t => nearF s t * (gaussianOmega (t-s) - millsL t)
  let P := fun t => nearF s t * nearProduct s (millsL z) t
  have hA (t : ℝ) : HasDerivAt A (D t) t := by
    simpa only [A,D,Function.comp_def,mul_one] using
      (nearStein_deriv (t-z)).comp t ((hasDerivAt_id' t).sub_const z)
  have hF (t : ℝ) : HasDerivAt (nearF s) (G t) t := nearF_deriv s t
  have hAc := continuous_iff_continuousAt.mpr fun t => (hA t).continuousAt
  have hDc : Continuous D := by
    have hr : Continuous (fun t => (t-z)^2/9) :=
      ((continuous_id.sub continuous_const).pow 2).div_const _
    exact (continuous_const.sub hr).div ((continuous_const.add hr).pow 2)
      (fun t => (sq_pos_of_pos (nearH_pos (t-z))).ne')
  have hAb : ∃ C, ∀ t, ‖A t‖ ≤ C :=
    ⟨2,fun t => by rw [Real.norm_eq_abs]; exact (nearStein_bound _).1⟩
  have hDb : ∃ C, ∀ t, ‖D t‖ ≤ C :=
    ⟨1,fun t => by rw [Real.norm_eq_abs]; exact (nearStein_bound _).2⟩
  have hi : Integrable (nearF s) := (near_mass hp 0 s).1
  have hz' : (∫ t, nearF s t) = 1 := (near_mass hp 0 s).2
  have hg : Integrable G := by
    simpa only [G,nearF,mul_sub] using (nearMix_moments s).1.sub' (near_first hp 0 s).1
  have h1 := hg.bdd_mul hAc.aestronglyMeasurable hAb
  have h2 := hi.bdd_mul hDc.aestronglyMeasurable hDb
  have h3 := hi.bdd_mul hAc.aestronglyMeasurable hAb
  have hparts := integral_mul_deriv_eq_deriv_mul_of_integrable hA hF h1 h2 h3
  obtain ⟨h4,hcov⟩ := near_covariance s (millsL z)
  change Integrable P at h4
  change (∫ t, P t) ≤ _ at hcov
  have h5 := (h4.const_mul C).add'' h2
  have hsum := integral_mono hi (h5.add'' h1) (by
    intro t
    change nearF s t ≤ C * P t + D t * nearF s t + A t * G t
    unfold P D A G
    linarith only [mul_le_mul_of_nonneg_left (gap9_stein_point hc hd hk hf s z t hl he) (nearF_pos s t).le])
  rw [hz',integral_add h5 h1, integral_add (h4.const_mul C) h2,
    integral_mul_left,hparts] at hsum
  linarith only [hsum,mul_le_mul_of_nonneg_left hcov hC]



variable {n : ℕ} {p v : Fin n → ℝ} {α h t : ℝ}

theorem PriceSolution.gap9_curvature (hs : PriceSolution α h p v) (ht : 0 ≤ t)
    (hc : 0 < c) (hd : 0 < d) (hk : c+d+1/3 ≤ C*c*d)
    (hf : Gap9Chords K c d) (hC : 0 ≤ C) (hm : K+1 ≤ gaussianM p v t) :
    1 ≤ C*deriv (gaussianM p v) t := by
  obtain ⟨_,_,_,hv⟩ := hs.price
  obtain ⟨y,hy,_,he,hd'⟩ := near_match_one hs.law (fun i hi => (hv i hi).1) hs.top t
  exact (gap9_single_floor hc hd hk hf hC (ht.trans hy) (hm.trans_eq he.symm)).trans
    (mul_le_mul_of_nonneg_left hd' hC)

theorem PriceSolution.gap9_low (hs : PriceSolution α h p v) (ht : 0 ≤ t)
    (hm : 2.5 ≤ gaussianM p v t) : 1/7 ≤ deriv (gaussianM p v) t := by
  have h1 := hs.gap9_curvature ht (c := 0.45) (d := 0.45) (C := 7) (K := 1.5)
    (by norm_num) (by norm_num) (by norm_num) (fun {_ _} h he => gap9_low_chord h he)
    (by norm_num) (by linarith only [hm])
  linarith only [h1]

theorem PriceSolution.gap9_high (hs : PriceSolution α h p v) (ht : 0 ≤ t)
    (hm : 4.1 ≤ gaussianM p v t) : 5/14 ≤ deriv (gaussianM p v) t := by
  have h1 := hs.gap9_curvature ht (c := 0.9) (d := 0.82) (C := 2.8) (K := 3.1)
    (by norm_num) (by norm_num) (by norm_num) (fun {_ _} h he => gap9_high_chord h he)
    (by norm_num) (by linarith only [hm])
  linarith only [h1]

end Selection
