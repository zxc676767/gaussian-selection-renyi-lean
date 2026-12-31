import Inter11Jump

noncomputable section
open Real Set Profiles
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ}

set_option maxHeartbeats 2400000 in
theorem PriceSolution.inter11_force15 (hs : PriceSolution α h p v)
    (hr : α-1 ≤ 1/15) {t : ℝ} (ht : 0 ≤ t)
    (he : deriv (gaussianM p v) t ≤ (α-1)*(gaussianM p v t)^2) :
    2 < gaussianM p v t := by
  obtain ⟨_,_,_,hv⟩ := hs.price
  obtain ⟨s,hy,_,hm,hd⟩ := near_match_one hs.law (fun i hi => (hv i hi).1) hs.top t
  obtain ⟨z,hz,hz'⟩ := near_mode (ht.trans hy)
  have hu := hd.trans (he.trans (mul_le_mul_of_nonneg_right hr (sq_nonneg (gaussianM p v t))))
  have hf : deriv (gaussianM (nearUniform 1) 0) s -
      (gaussianM (nearUniform 1) 0 s - millsL z)^2 ≤ (millsL z)^2/14 := by
    rw [hm]
    linarith only [hu,sq_nonneg (14*gaussianM p v t-15*millsL z)]
  have hp := millsL_pos z
  have h0 := short9_stein (fun r => near_stein_point s z r hz hz')
  have hl1 : 1.18 ≤ millsL z := by
    by_contra! h
    linarith only [h0,hf,pow_le_pow_left₀ hp.le h.le 2]
  have h1 := inter11_step15 (K := 1.18) (c := 0.253) (d := 0.446) (C := 9.16)
    (by norm_num) (by norm_num) (by norm_num)
    (fun {_ _} h e => inter11_chord_general (K := 1.18) (c := 0.253) (d := 0.446) (a := 1.50)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h e) hz' hl1
  have hl2 : 1.23 ≤ millsL z := by
    by_contra! h
    linarith only [h1,hf,pow_le_pow_left₀ hp.le h.le 2]
  have h2 := inter11_step15 (K := 1.23) (c := 0.286) (d := 0.48) (C := 8.04)
    (by norm_num) (by norm_num) (by norm_num)
    (fun {_ _} h e => inter11_chord_general (K := 1.23) (c := 0.286) (d := 0.48) (a := 1.50)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h e) hz' hl2
  have hl3 : 1.3 ≤ millsL z := by
    by_contra! h
    linarith only [h2,hf,pow_le_pow_left₀ hp.le h.le 2]
  have h3 := inter11_step15 (K := 1.3) (c := 0.33) (d := 0.52) (C := 7)
    (by norm_num) (by norm_num) (by norm_num)
    (fun {_ _} h e => inter11_chord_general (K := 1.3) (c := 0.33) (d := 0.52) (a := 1.50)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h e) hz' hl3
  have hl4 : 1.4 ≤ millsL z := by
    by_contra! h
    linarith only [h3,hf,pow_le_pow_left₀ hp.le h.le 2]
  have h4 := inter11_step15 (K := 1.4) (c := 0.4) (d := 0.59) (C := 5.63)
    (by norm_num) (by norm_num) (by norm_num)
    (fun {_ _} h e => inter11_chord_general (K := 1.4) (c := 0.4) (d := 0.59) (a := 1.50)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h e) hz' hl4
  have hl5 : 1.57 ≤ millsL z := by
    by_contra! h
    linarith only [h4,hf,pow_le_pow_left₀ hp.le h.le 2]
  have h5 := inter11_step15 (K := 1.57) (c := 0.5) (d := 0.66) (C := 4.54)
    (by norm_num) (by norm_num) (by norm_num)
    (fun {_ _} h e => inter11_chord_general (K := 1.57) (c := 0.5) (d := 0.66) (a := 1.52)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h e) hz' hl5
  have hl6 : 1.75 ≤ millsL z := by
    by_contra! h
    linarith only [h5,hf,pow_le_pow_left₀ hp.le h.le 2]
  have h6 := inter11_step15 (K := 1.75) (c := 0.565) (d := 0.66) (C := 4.2)
    (by norm_num) (by norm_num) (by norm_num)
    (fun {_ _} h e => inter11_chord_general (K := 1.75) (c := 0.565) (d := 0.66) (a := 1.70)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h e) hz' hl6
  have hl7 : 1.82 ≤ millsL z := by
    by_contra! h
    linarith only [h6,hf,pow_le_pow_left₀ hp.le h.le 2]
  have h7 := inter11_step15 (K := 1.82) (c := 0.588) (d := 0.68) (C := 4.02)
    (by norm_num) (by norm_num) (by norm_num)
    (fun {_ _} h e => inter11_chord_general (K := 1.82) (c := 0.588) (d := 0.68) (a := 1.77)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h e) hz' hl7
  have hl8 : 1.86 ≤ millsL z := by
    by_contra! h
    linarith only [h7,hf,pow_le_pow_left₀ hp.le h.le 2]
  have h8 := inter11_step15 (K := 1.86) (c := 0.6) (d := 0.706) (C := 3.89)
    (by norm_num) (by norm_num) (by norm_num)
    (fun {_ _} h e => inter11_chord_general (K := 1.86) (c := 0.6) (d := 0.706) (a := 1.81)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h e) hz' hl8
  have hl9 : 1.89 ≤ millsL z := by
    by_contra! h
    linarith only [h8,hf,pow_le_pow_left₀ hp.le h.le 2]
  have h9 := inter11_step15 (K := 1.89) (c := 0.611) (d := 0.726) (C := 3.78)
    (by norm_num) (by norm_num) (by norm_num)
    (fun {_ _} h e => inter11_chord_general (K := 1.89) (c := 0.611) (d := 0.726) (a := 1.84)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h e) hz' hl9
  have hl10 : 1.9 ≤ millsL z := by
    by_contra! h
    linarith only [h9,hf,pow_le_pow_left₀ hp.le h.le 2]
  have h10 := inter11_step15 (K := 1.9) (c := 0.614) (d := 0.733) (C := 3.74)
    (by norm_num) (by norm_num) (by norm_num)
    (fun {_ _} h e => inter11_chord_general (K := 1.9) (c := 0.614) (d := 0.733) (a := 1.85)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h e) hz' hl10
  rw [hm] at h10
  have hm' := gaussianM_pos hs.law v t
  by_contra! h
  linarith only [h10,hu,sq_nonneg (gaussianM p v t-millsL z),pow_le_pow_left₀ hm'.le h 2]

theorem PriceSolution.inter11_slope15 (hs : PriceSolution α h p v)
    {t : ℝ} (ht : 0 ≤ t) (hm : 1.71 ≤ gaussianM p v t) :
    0.18 ≤ deriv (gaussianM p v) t := by
  obtain ⟨_,_,_,hv⟩ := hs.price
  obtain ⟨s,hy,_,he,hd⟩ := near_match_one hs.law (fun i hi => (hv i hi).1) hs.top t
  obtain ⟨z,hz,hz'⟩ := near_mode (ht.trans hy)
  by_contra! hbad
  have hl : 1.42 ≤ millsL z := by
    by_contra! h
    have h0 := short9_stein (fun r => near_stein_point s z r hz hz')
    rw [he] at h0
    have hh : 0.29 ≤ gaussianM p v t-millsL z := by linarith only [hm,h]
    linarith only [h0,hd,hbad,pow_le_pow_left₀ (by norm_num) hh 2]
  have hh := inter11_step15 (K := 1.42) (c := 0.41) (d := 0.60) (C := 5.5)
    (by norm_num) (by norm_num) (by norm_num)
    (fun {_ _} h e => inter11_chord_general (K := 1.42) (c := 0.41) (d := 0.60) (a := 1.5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h e) hz' hl
  rw [he] at hh
  linarith only [hbad,hh,hd,sq_nonneg (gaussianM p v t-millsL z)]

end Selection
