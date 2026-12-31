import Inter11Ladder

noncomputable section
open Real Set Profiles
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ}

set_option maxHeartbeats 1100000 in
theorem PriceSolution.inter11_force18 (hs : PriceSolution α h p v)
    (hr : α-1 ≤ 1/18) {t : ℝ} (ht : 0 ≤ t)
    (he : deriv (gaussianM p v) t ≤ (α-1)*(gaussianM p v t)^2) :
    2.24 < gaussianM p v t := by
  obtain ⟨_,_,_,hv⟩ := hs.price
  obtain ⟨s,hy,_,hm,hd⟩ := near_match_one hs.law (fun i hi => (hv i hi).1) hs.top t
  obtain ⟨z,hz,hz'⟩ := near_mode (ht.trans hy)
  have hu := hd.trans (he.trans (mul_le_mul_of_nonneg_right hr (sq_nonneg (gaussianM p v t))))
  have hf : deriv (gaussianM (nearUniform 1) 0) s -
      (gaussianM (nearUniform 1) 0 s - millsL z)^2 ≤ (millsL z)^2/17 := by
    rw [hm]
    linarith only [hu,sq_nonneg (17*gaussianM p v t-18*millsL z)]
  have hp := millsL_pos z
  have h0 := short9_stein (fun r => near_stein_point s z r hz hz')
  have hl1 : 1.3 ≤ millsL z := by
    by_contra! h
    linarith only [h0,hf,pow_le_pow_left₀ hp.le h.le 2]
  have h1 := short9_stein (fun r => gap9_stein_point (C := 7) (K := 1.3) (c := 0.33) (d := 0.52)
    (by norm_num) (by norm_num) (by norm_num) (fun {_ _} h he => inter11_chord1 h he) s z r hl1 hz')
  have hl2 : 1.5 ≤ millsL z := by
    by_contra! h
    linarith only [h1,hf,pow_le_pow_left₀ hp.le h.le 2]
  have h2 := short9_stein (fun r => gap9_stein_point (C := 4.79) (K := 1.5) (c := 0.466) (d := 0.655)
    (by norm_num) (by norm_num) (by norm_num) (fun {_ _} h he => inter11_chord2 h he) s z r hl2 hz')
  have hl3 : 1.88 ≤ millsL z := by
    by_contra! h
    linarith only [h2,hf,pow_le_pow_left₀ hp.le h.le 2]
  have h3 := short9_stein (fun r => gap9_stein_point (C := 4.11) (K := 1.88) (c := 0.54) (d := 0.72)
    (by norm_num) (by norm_num) (by norm_num) (fun {_ _} h he => inter11_chord3 h he) s z r hl3 hz')
  have hl4 : 2 ≤ millsL z := by
    by_contra! h
    linarith only [h3,hf,pow_le_pow_left₀ hp.le h.le 2]
  have h4 := short9_stein (fun r => gap9_stein_point (C := 3.58) (K := 2) (c := 0.66) (d := 0.73)
    (by norm_num) (by norm_num) (by norm_num) (fun {_ _} h he => inter11_chord4 h he) s z r hl4 hz')
  rw [hm] at h4
  have hm' := gaussianM_pos hs.law v t
  by_contra! h
  linarith only [h4,hu,sq_nonneg (gaussianM p v t-millsL z),pow_le_pow_left₀ hm'.le h 2]

end Selection
