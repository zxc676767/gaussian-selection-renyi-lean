import Inter11Anchor14

noncomputable section
open Real Set Profiles
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ}

set_option maxHeartbeats 2400000 in
theorem PriceSolution.inter11_force14 (hs : PriceSolution α h p v)
    (hr : α-1 ≤ 1/14) {t : ℝ} (ht : 0 ≤ t)
    (he : deriv (gaussianM p v) t ≤ (α-1)*(gaussianM p v t)^2) :
    2 < gaussianM p v t := by
  obtain ⟨_,_,_,hv⟩ := hs.price
  obtain ⟨s,hy,_,hm,hd⟩ := near_match_one hs.law (fun i hi => (hv i hi).1) hs.top t
  obtain ⟨z,hz,hz'⟩ := near_mode (ht.trans hy)
  have hu := hd.trans (he.trans (mul_le_mul_of_nonneg_right hr (sq_nonneg (gaussianM p v t))))
  have hf : deriv (gaussianM (nearUniform 1) 0) s -
      (gaussianM (nearUniform 1) 0 s - millsL z)^2 ≤ (millsL z)^2/13 := by
    rw [hm]
    linarith only [hu,sq_nonneg (13*gaussianM p v t-14*millsL z)]
  have hp := millsL_pos z
  have h0 := short9_stein (fun r => near_stein_point s z r hz hz')
  have hl1 : 1.14 ≤ millsL z := by
    by_contra! h
    linarith only [h0,hf,pow_le_pow_left₀ hp.le h.le 2]
  have h1 := inter11_node14 (K := 1.14) (c := 0.301) (d := 0.418) (C := 8.37)
    (a := 1.090) (b := -0.56) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (inter11_omega14 (by norm_num)) (inter11_omega14 (by norm_num))
    (inter11_omega14 (by norm_num)) (inter11_omega14 (by norm_num)) hl1 hz'
  have hl2 : 1.246 ≤ millsL z := by
    by_contra! h
    linarith only [h1,hf,pow_le_pow_left₀ hp.le h.le 2]
  have h2 := inter11_node14 (K := 1.246) (c := 0.362) (d := 0.489) (C := 6.7)
    (a := 1.196) (b := -0.7) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (inter11_omega14 (by norm_num)) (inter11_omega14 (by norm_num))
    (inter11_omega14 (by norm_num)) (inter11_omega14 (by norm_num)) hl2 hz'
  have hl3 : 1.392 ≤ millsL z := by
    by_contra! h
    linarith only [h2,hf,pow_le_pow_left₀ hp.le h.le 2]
  have h3 := inter11_node14 (K := 1.392) (c := 0.447) (d := 0.587) (C := 5.22)
    (a := 1.342) (b := -0.87) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (inter11_omega14 (by norm_num)) (inter11_omega14 (by norm_num))
    (inter11_omega14 (by norm_num)) (inter11_omega14 (by norm_num)) hl3 hz'
  have hl4 : 1.578 ≤ millsL z := by
    by_contra! h
    linarith only [h3,hf,pow_le_pow_left₀ hp.le h.le 2]
  have h4 := inter11_node14 (K := 1.578) (c := 0.551) (d := 0.704) (C := 4.1)
    (a := 1.528) (b := -1.1) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (inter11_omega14 (by norm_num)) (inter11_omega14 (by norm_num))
    (inter11_omega14 (by norm_num)) (inter11_omega14 (by norm_num)) hl4 hz'
  have hl5 : 1.78 ≤ millsL z := by
    by_contra! h
    linarith only [h4,hf,pow_le_pow_left₀ hp.le h.le 2]
  have h5 := inter11_node14 (K := 1.78) (c := 0.641) (d := 0.73) (C := 3.65)
    (a := 1.730) (b := -1.34) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (inter11_omega14 (by norm_num)) (inter11_omega14 (by norm_num))
    (inter11_omega14 (by norm_num)) (inter11_omega14 (by norm_num)) hl5 hz'
  have hl6 : 1.887 ≤ millsL z := by
    by_contra! h
    linarith only [h5,hf,pow_le_pow_left₀ hp.le h.le 2]
  have h6 := inter11_node14 (K := 1.887) (c := 0.688) (d := 0.75) (C := 3.44)
    (a := 1.837) (b := -1.46) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (inter11_omega14 (by norm_num)) (inter11_omega14 (by norm_num))
    (inter11_omega14 (by norm_num)) (inter11_omega14 (by norm_num)) hl6 hz'
  rw [hm] at h6
  have hm' := gaussianM_pos hs.law v t
  by_contra! h
  linarith only [h6,hu,sq_nonneg (gaussianM p v t-millsL z),pow_le_pow_left₀ hm'.le h 2]

end Selection
