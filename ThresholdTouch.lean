import ThresholdDouble

noncomputable section
open Real Selection MeasureTheory Filter Set
open scoped Topology
namespace SharpGap

variable {n : ℕ} {p v : Fin n → ℝ} {i j : Fin n}

theorem doubleRatio {a u x y : ℝ} (hau : a < u) (hxy : x < y) :
    doubleKernel a u x * doubleKernel a a y ≤
      doubleKernel a a x * doubleKernel a u y := by
  have h := omegaRatio_anti (neg_lt_neg hau) hxy
  change gaussianOmega (y + -a) / gaussianOmega (y + -u) <
    gaussianOmega (x + -a) / gaussianOmega (x + -u) at h
  simp only [← sub_eq_add_neg, div_lt_div_iff₀ (gaussianOmega_pos _) (gaussianOmega_pos _)] at h
  unfold doubleKernel
  linarith [mul_le_mul_of_nonneg_left h.le (show 0 ≤ (gaussianPhi (x-a))^2 *
    (gaussianPhi (y-a))^2 by positivity)]

theorem double_compare (hp : Law p) (hi : 0 < p i) (hj : 0 < p j)
    (hne : i ≠ j) (he : v i = v j) {u : ℝ} (hu : v i < u) :
    doubleJ (v i) u * gaussianJ p v (v i) ≤ doubleJ (v i) (v i) * gaussianJ p v u := by
  let h := restWeight p v i j
  have heq (s : ℝ) : (fun t => doubleKernel (v i) s t * h t) =
      (fun t => gaussianK p v t * gaussianOmega (t-s)) := by
    funext t
    rw [gaussianK,← Finset.mul_prod_erase _ _ (mem_positiveSupport.mpr hi),
      ← Finset.mul_prod_erase ((positiveSupport p).erase i) _ (Finset.mem_erase.mpr
        ⟨hne.symm,mem_positiveSupport.mpr hj⟩),← he]
    unfold doubleKernel h restWeight
    ring
  have hi' (s : ℝ) : Integrable (fun t => doubleKernel (v i) s t * h t) := by
    rw [heq]; exact gaussianJ_kernel_integrable hp v _
  have hc := weight_favoured (double_int _ u) (double_int _ _)
    (hi' u) (hi' (v i)) (fun _ _ hxy => doubleRatio hu hxy) (restWeight_mono _ _ _ _)
  rw [heq u, heq (v i)] at hc
  rw [double_eq, double_eq]
  exact hc

theorem double_lower (hp : Law p) (hi : 0 < p i) (hj : 0 < p j) (hne : i ≠ j)
    (he : v i = v j) :
    2/√π ≤ deriv (gaussianJ p v) (v i) / gaussianJ p v (v i) := by
  let J := gaussianJ p v
  let a := v i
  have hd := (((gaussianJ_differentiable hp v a).hasDerivAt.const_mul (doubleJ a a)).sub
    ((double_d a).mul_const (J a)))
  have h0 : 0 ≤ doubleJ a a * deriv J a - 1/√π * J a := by
    apply ge_of_tendsto hd.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    rw [smul_eq_mul]
    change 0 ≤ t⁻¹ * ((doubleJ a a * J (a+t) - doubleJ a (a+t)*J a) -
      (doubleJ a a*J a - doubleJ a a*J a))
    rw [sub_self,sub_zero]
    exact mul_nonneg (inv_nonneg.mpr ht'.le)
      (sub_nonneg.mpr (double_compare hp hi hj hne he (lt_add_of_pos_right _ ht')))
  rw [double_base] at h0
  rw [le_div_iff₀ (gaussianJ_pos hp v _)]
  change 2/√π * J a ≤ deriv J a
  rw [show 2/√π = 2*(1/√π) by ring]
  linarith

end SharpGap
