import Full10Slope
noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ}
theorem PriceSolution.full10_force35 (hs : PriceSolution α h p v)
    (hr : α-1 ≤ 1/35) {t : ℝ} (ht : 0 ≤ t)
    (he : deriv (gaussianM p v) t ≤ (α-1)*(gaussianM p v t)^2) :
    3.75 < gaussianM p v t := by
  obtain ⟨_,_,_,hv⟩ := hs.price
  obtain ⟨s,hy,_,hm,hd⟩ := near_match_one hs.law (fun i hi => (hv i hi).1) hs.top t
  obtain ⟨z,hz,hz'⟩ := near_mode (ht.trans hy)
  have hu := hd.trans (he.trans (mul_le_mul_of_nonneg_right hr (sq_nonneg (gaussianM p v t))))
  have hf : deriv (gaussianM (nearUniform 1) 0) s -
      (gaussianM (nearUniform 1) 0 s - millsL z)^2 ≤ (millsL z)^2/34 := by
    rw [hm]
    linarith only [hu,sq_nonneg (34*gaussianM p v t-35*millsL z)]
  have hp := millsL_pos z
  have h0 := short9_stein (fun r => near_stein_point s z r hz hz')
  have hl1 : 1.5 ≤ millsL z := by
    by_contra! h
    linarith only [h0,hf,pow_le_pow_left₀ hp.le h.le 2]
  have h1 := short9_stein (fun r => gap9_stein_point (c := 0.45) (d := 0.45)
    (C := 7) (K := 1.5) (by norm_num) (by norm_num) (by norm_num)
    (fun {_ _} h he => gap9_low_chord h he) s z r hl1 hz')
  have hl2 : 2.14 ≤ millsL z := by
    by_contra! h
    linarith only [h1,hf,pow_le_pow_left₀ hp.le h.le 2]
  have h2 := short9_stein (fun r => gap8_stein_point s z r hl2 hz')
  have hl3 : 2.85 ≤ millsL z := by
    by_contra! h
    linarith only [h2,hf,pow_le_pow_left₀ hp.le h.le 2]
  have h3 := short9_stein (fun r => gap9_stein_point (c := 0.8) (d := 0.75)
    (C := 3.2) (K := 2.85) (by norm_num) (by norm_num) (by norm_num)
    (fun {_ _} h he => short9_mid_chord h he) s z r hl3 hz')
  have hl4 : 3.1 ≤ millsL z := by
    by_contra! h
    linarith only [h3,hf,pow_le_pow_left₀ hp.le h.le 2]
  obtain ⟨ha,hb⟩ := full10_slope_mid hl4 hz'
  obtain ⟨hc,hd'⟩ := gap9_high_chord hl4 hz'
  have h4 := short9_stein (full10_split (C := 2.7)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ha hb hc hd' hz')
  have hl5 : 3.53 ≤ millsL z := by
    by_contra! h
    linarith only [h4,hf,pow_le_pow_left₀ hp.le h.le 2]
  obtain ⟨ha5,hb5,hc5⟩ := full10_slope_high hl5 hz'
  have hd5 := (full10_chord hl5 hz').2
  have h5 := short9_stein (full10_split (C := 2.4885)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ha5 hb5 hc5 hd5 hz')
  rw [hm] at h5
  have hm' := gaussianM_pos hs.law v t
  by_contra! h
  linarith only [h5,hu,sq_nonneg (gaussianM p v t-millsL z),pow_le_pow_left₀ hm'.le h 2]



end Selection
