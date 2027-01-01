import Upper17Mix

noncomputable section
open Real Set ProbabilityTheory
namespace Selection

def upper17Slope (t a d : ℝ) (k : ℕ) :=
  (k:ℝ) * gaussianPhi (t+a*d)^(k-1) * (gaussianPDFReal 0 1 (t+a*d) * a)

theorem upper17_slope (t a d : ℝ) (k : ℕ) :
    HasDerivAt (fun x => gaussianPhi (t+a*x)^k) (upper17Slope t a d k) d := by
  simpa only [upper17Slope,Function.comp_def,mul_one] using
    ((gaussianPhi_deriv (t+a*d)).comp d (((hasDerivAt_id' d).const_mul a).const_add t)).pow k

theorem upper17_slope_le (t d : ℝ) {a : ℝ} (ha : 0 ≤ a) (k : ℕ) :
    0 ≤ upper17Slope t a d k :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_pos (gaussianPhi_pos _) _).le)
    (mul_nonneg (gaussianPDFReal_pos _ _ _ one_ne_zero).le ha)

theorem upper17_slope_pos (t d : ℝ) {k : ℕ} (hk : 0 < k) :
    0 < upper17Slope t 1 d k :=
  mul_pos (mul_pos (Nat.cast_pos.mpr hk) (pow_pos (gaussianPhi_pos _) _))
    (mul_pos (gaussianPDFReal_pos _ _ _ one_ne_zero) zero_lt_one)

theorem upper17_first_deriv {m : ℕ} (k l : ℕ) (hm : 0 < m)
    (t d : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    0 < deriv (fun x => (upper17Mix k l m 0 (u*x) x t).re) d := by
  simp_rw [upper17_mix_apply]
  have hf := ((upper17_slope t 0 d k).mul (upper17_slope t u d l)).mul
    (upper17_slope t 1 d m)
  simp only [zero_mul,one_mul] at hf
  rw [hf.deriv]
  exact add_pos_of_nonneg_of_pos
    (mul_nonneg (add_nonneg
      (mul_nonneg (upper17_slope_le _ _ le_rfl _) (pow_pos (gaussianPhi_pos _) _).le)
      (mul_nonneg (pow_pos (gaussianPhi_pos _) _).le (upper17_slope_le _ _ hu _)))
      (pow_pos (gaussianPhi_pos _) _).le)
    (mul_pos (mul_pos (pow_pos (gaussianPhi_pos _) _) (pow_pos (gaussianPhi_pos _) _))
      (upper17_slope_pos _ _ hm))

theorem upper17_last_deriv {k : ℕ} (hk : 0 < k) (l m : ℕ)
    (t d : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    0 < deriv (fun x => (upper17Mix k l m x (v*x) 0 t).re) d := by
  simp_rw [upper17_mix_apply]
  have hf := ((upper17_slope t 1 d k).mul (upper17_slope t v d l)).mul
    (upper17_slope t 0 d m)
  simp only [zero_mul,one_mul] at hf
  rw [hf.deriv]
  exact add_pos_of_pos_of_nonneg
    (mul_pos (add_pos_of_pos_of_nonneg
      (mul_pos (upper17_slope_pos _ _ hk) (pow_pos (gaussianPhi_pos _) _))
      (mul_nonneg (pow_pos (gaussianPhi_pos _) _).le (upper17_slope_le _ _ hv _)))
      (pow_pos (gaussianPhi_pos _) _))
    (mul_nonneg (mul_nonneg (pow_pos (gaussianPhi_pos _) _).le (pow_pos (gaussianPhi_pos _) _).le)
      (upper17_slope_le _ _ le_rfl _))

end Selection