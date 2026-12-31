import Inter11Boost

noncomputable section
open Real Set Profiles
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {α h x m r y : ℝ}

theorem inter11_chords_strong {z w : ℝ} (hz : 1.5 ≤ millsL z) (he : millsL z = gaussianOmega w) :
    1.5*0.466 ≤ millsL z-millsL (z-1.5) ∧
    1.5*0.62 ≤ gaussianOmega w-gaussianOmega (w+1.5) := by
  refine ⟨(inter11_chords hz he).1,?_⟩
  rcases le_total (-1) w with hw|hw
  · have hh := gaussianOmega_strictAnti.antitone
      (show (1:ℝ)/2 ≤ w+1.5 by linarith only [hw])
    linarith only [hz,he,hh,moment_short_half]
  have h1 : 1.5 ≤ gaussianOmega (-1) := by
    by_contra! h
    have hh := millsQ_pos (-1)
    unfold millsQ millsV millsL at hh
    have hp := millsL_pos (-1)
    unfold millsL at hp
    linarith only [hh,h,mul_nonneg (sub_nonneg.mpr h.le) hp.le]
  have hi := near_omega_inc (show (0:ℝ) ≤ 1.5 by norm_num) hw
  dsimp only at hi
  rw [show (-1:ℝ)+1.5 = 1/2 by norm_num] at hi
  linarith only [hi,h1,moment_short_half]

theorem PriceSolution.inter11_strong (hs : PriceSolution α h p v)
    (hr : α-1 ≤ 1/24) {t : ℝ} (ht : 0 ≤ t)
    (he : deriv (gaussianM p v) t ≤ (α-1)*(gaussianM p v t)^2) :
    2.44 < gaussianM p v t := by
  obtain ⟨_,_,_,hv⟩ := hs.price
  obtain ⟨s,hy,_,hm,hd⟩ := near_match_one hs.law (fun i hi => (hv i hi).1) hs.top t
  obtain ⟨z,hz,hz'⟩ := near_mode (ht.trans hy)
  have hu := hd.trans (he.trans (mul_le_mul_of_nonneg_right hr (sq_nonneg (gaussianM p v t))))
  have hf : deriv (gaussianM (nearUniform 1) 0) s -
      (gaussianM (nearUniform 1) 0 s - millsL z)^2 ≤ (millsL z)^2/23 := by
    rw [hm]
    linarith only [hu,sq_nonneg (23*gaussianM p v t-24*millsL z)]
  have hp := millsL_pos z
  have h0 := short9_stein (fun r => near_stein_point s z r hz hz')
  have hl1 : 1.5 ≤ millsL z := by
    by_contra! h
    linarith only [h0,hf,pow_le_pow_left₀ hp.le h.le 2]
  have h1 := short9_stein (fun r => gap9_stein_point (c := 0.466) (d := 0.62)
    (C := 4.95) (K := 1.5) (by norm_num) (by norm_num) (by norm_num)
    (fun {_ _} h he => inter11_chords_strong h he) s z r hl1 hz')
  have hl2 : 2.14 ≤ millsL z := by
    by_contra! h
    linarith only [h1,hf,pow_le_pow_left₀ hp.le h.le 2]
  have h2 := short9_stein (fun r => gap8_stein_point s z r hl2 hz')
  rw [hm] at h2
  have hm' := gaussianM_pos hs.law v t
  by_contra! h
  linarith only [h2,hu,sq_nonneg (gaussianM p v t-millsL z),pow_le_pow_left₀ hm'.le h 2]

theorem inter11_fisher_gap (hp : Law p)
    (hu : gaussianM p v 0 ≤ 1.28) (ht : 0 < x)
    (hc : ∀ s ∈ Icc 0 x, deriv (gaussianM p v) s < 1-1/3) :
    logGap (gaussianJ p v) x ≤ 1.28*x+x^2/3 := by
  let G := fun t => logGap (gaussianJ p v) t - (1.28*t+t^2/3)
  let g := fun t => gaussianM p v t - (1.28+2*t/3)
  have hd (s : ℝ) : HasDerivAt G (g s) s := by
    simpa [G,g] using
      (gaussianLogGap_deriv hp v s).sub
        (((hasDerivAt_id' s).const_mul 1.28).add (((hasDerivAt_id' s).pow 2).div_const 3))
  obtain ⟨s,hs,he⟩ := exists_hasDerivAt_eq_slope G g ht
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  have hh := short9_drift hp hs.1 (by norm_num : (0:ℝ)<3) (c := v)
    (fun t ht => hc t ⟨ht.1,ht.2.trans hs.2.le⟩)
  have hg : g s ≤ 0 := by
    unfold g
    linarith only [hu,hh]
  rw [he] at hg
  have h := (div_le_iff₀ (sub_pos.mpr ht)).mp hg
  unfold G at h
  rw [logGap_zero _ (gaussianJ_pos hp v 0)] at h
  linarith only [h]

end Selection
