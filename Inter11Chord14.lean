import Inter11Jump

noncomputable section
open Real Set Profiles
namespace Selection

theorem inter11_14_growth {κ : ℝ} (hk : 0 ≤ κ) {f : ℝ → ℝ}
    (hf : StrictConcaveOn ℝ univ f) (hm : Monotone f)
    (h0 : f 0 = 0) (h1 : κ ≤ f 1) (h2 : 1.5*κ ≤ f 2) (r : ℝ) (hr : 0 ≤ r) :
    κ*r ≤ f r * nearH r ∧ f (-r) ≤ -(κ*r) := by
  have hH : 1 ≤ nearH r := by unfold nearH; exact le_add_of_nonneg_right (by positivity)
  have hN : 0 ≤ f r := h0.symm.trans_le (hm hr)
  rcases hr.eq_or_lt with e|hpos
  · subst r
    simp [h0]
  constructor
  · rcases lt_or_ge r 1 with hu|hu
    · apply le_trans _ (le_mul_of_one_le_right hN hH)
      have h := hf.secant_strict_mono (mem_univ 0) (mem_univ r) (mem_univ 1)
        hpos.ne' (by norm_num) hu
      rw [h0,sub_zero,sub_zero,sub_zero,sub_zero,div_lt_div_iff₀ (by norm_num) hpos] at h
      linarith only [h,mul_le_mul_of_nonneg_right h1 hr]
    rcases lt_or_ge r 2 with hu'|hu'
    · have h := hf.concaveOn.2 (mem_univ (1:ℝ)) (mem_univ (2:ℝ))
        (sub_nonneg.mpr hu'.le) (sub_nonneg.mpr hu) (by ring : 2-r+(r-1)=1)
      simp only [smul_eq_mul,show (2-r)*1+(r-1)*2 = r by ring] at h
      have hb : κ*(r+1)/2 ≤ f r := by
        linarith only [h,mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hu'.le),
          mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hu)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (nearH_pos r).le)
      have he : 2*r ≤ (r+1)*nearH r := by
        unfold nearH
        linarith only [sq_nonneg (r-1.4),mul_nonneg (sub_nonneg.mpr hu)
          (sq_nonneg (r-1.5)),sq_nonneg (r-1.5),hu,hu']
      linarith only [mul_le_mul_of_nonneg_left he hk]
    have h := mul_le_mul_of_nonneg_right (h2.trans (hm hu')) (nearH_pos r).le
    unfold nearH at h ⊢
    linear_combination h + (1/6)*mul_nonneg hk (sq_nonneg (r-3))
  have hneg := neg_lt_zero.mpr hpos
  have h := hf.slope_anti_adjacent (mem_univ (-r)) (mem_univ 1) hneg (by norm_num)
  rw [h0,sub_zero,sub_zero,zero_sub,zero_sub,neg_neg,div_lt_div_iff₀ (by norm_num) hpos] at h
  linarith only [h,mul_le_mul_of_nonneg_right h1 hr]

theorem inter11_14_left_growth {κ : ℝ} (hk : 0 ≤ κ) (z : ℝ)
    (hcut : κ ≤ millsL z - millsL (z-1))
    (hcut' : 1.5*κ ≤ millsL z - millsL (z-2)) (r : ℝ) (hr : 0 ≤ r) :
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
  apply inter11_14_growth hk (f := f)
    (hA.strictConcaveOn_univ_of_deriv (continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt))
    (fun _ _ h => sub_le_sub_left (millsL_strict.monotone (sub_le_sub_left h z)) _)
    (by simp [f]) hcut hcut' r hr

theorem inter11_14_right_growth {κ : ℝ} (hk : 0 ≤ κ) (z : ℝ)
    (hcut : κ ≤ gaussianOmega z - gaussianOmega (z+1))
    (hcut' : 1.5*κ ≤ gaussianOmega z - gaussianOmega (z+2)) (r : ℝ) (hr : 0 ≤ r) :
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
  apply inter11_14_growth hk (f := f)
    (hA.strictConcaveOn_univ_of_deriv (continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt))
    (fun a b h => sub_le_sub_left (gaussianOmega_strictAnti.antitone (show z+a ≤ z+b by linarith)) _)
    (by simp [f]) hcut hcut' r hr


variable {c d C K : ℝ}

def Inter11Chords (K c d : ℝ) : Prop :=
  ∀ {z w : ℝ}, K ≤ millsL z → millsL z = gaussianOmega w →
    c ≤ millsL z-millsL (z-1) ∧ 1.5*c ≤ millsL z-millsL (z-2) ∧
    d ≤ gaussianOmega w-gaussianOmega (w+1) ∧ 1.5*d ≤ gaussianOmega w-gaussianOmega (w+2)

theorem inter11_14_increment (hc : 0 < c) (hd : 0 < d) (hk : c+d+1/3 ≤ C*c*d)
    (hf : Inter11Chords K c d) (s z r : ℝ) (hz : K ≤ millsL z)
    (he : millsL z = gaussianOmega (z-s)) :
    let a := millsL (z+r) - millsL z
    let b := gaussianOmega (z-s) - gaussianOmega (z+r-s)
    r^2/3+r*(a+b) ≤ C*a*b*nearH r := by
  obtain ⟨h1,h1',h2,h2'⟩ := hf hz he
  dsimp only
  rw [show z+r-s = z-s+r by ring]
  rcases le_total 0 r with hr|hr
  · have hl := (inter11_14_left_growth hc.le z h1 h1' r hr).2
    rw [sub_neg_eq_add] at hl
    have hR := (inter11_14_right_growth hd.le (z-s) h2 h2' r hr).1
    exact gap9_chord_combine hc hd hk hr (by linarith only [hl]) hR
  have hr' := neg_nonneg.mpr hr
  have hl := (inter11_14_left_growth hc.le z h1 h1' (-r) hr').1
  rw [sub_neg_eq_add] at hl
  have hR := (inter11_14_right_growth hd.le (z-s) h2 h2' (-r) hr').2
  rw [neg_neg] at hR
  have hu := gap9_chord_combine (a := -(gaussianOmega (z-s)-gaussianOmega (z-s+r))) hd hc
    (show d+c+1/3 ≤ C*d*c by linarith only [hk]) hr' (by linarith only [hR]) hl
  rw [show nearH (-r) = nearH r from by simp [nearH]] at hu
  linear_combination hu

theorem inter11_14_stein_point (hc : 0 < c) (hd : 0 < d) (hk : c+d+1/3 ≤ C*c*d)
    (hf : Inter11Chords K c d) (s z t : ℝ) (hz : K ≤ millsL z)
    (he : millsL z = gaussianOmega (z-s)) :
    1 ≤ C*nearProduct s (millsL z) t + nearSteinD (t-z) +
      (gaussianOmega (t-s) - millsL t)*nearStein (t-z) := by
  have h := inter11_14_increment hc hd hk hf s z (t-z) hz he
  dsimp only at h
  rw [show z+(t-z) = t by ring] at h
  have hu := gap9_stein_algebra h
  rw [← he] at hu
  unfold nearProduct
  linarith only [hu]

end Selection
