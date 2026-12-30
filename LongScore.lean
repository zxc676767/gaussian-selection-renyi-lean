import LongTangent

/-! Use finite differences instead of assuming moment identities. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n : ℕ} {p : Fin n → ℝ}

theorem long_difference (hp : Law p) (v : Fin n → ℝ) {y B m u : ℝ} (hu : 0 < u) (hB : 0 ≤ B)
    (hs : ∀ t, gaussianReverseSum p v (m+y) ≤ gaussianReverseSum p v t + B*(t-(m+y))) :
    (gaussianReverseSum p v (m+y)+B*m) * gaussianJ p v y ≤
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
  exact integral_mono (h.const_mul _) (hi.add (hdiff.const_mul B)) (long_kernel_order p v hu hB hs)

theorem long_reverse_bound (hp : Law p) (v : Fin n → ℝ) (x : ℝ) :
    gaussianReverseSum p v (gaussianM p v x-x) ≤ gaussianM p v x := by
  let m := gaussianM p v x
  let y := -x
  obtain ⟨B,hB,hs⟩ := reverse_sum_tangent p v (m+y)
  have hd := (gaussianJ_differentiable hp v y).hasDerivAt.tendsto_slope_zero_right
  have ht := (hd.const_mul B).const_add (deriv (gaussianJ p v) y)
  have hb : (gaussianReverseSum p v (m+y)+B*m) * gaussianJ p v y ≤
      deriv (gaussianJ p v) y + B * deriv (gaussianJ p v) y := by
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [smul_eq_mul,mul_comm u⁻¹,← div_eq_mul_inv]
    exact long_difference hp v hu hB hs
  have he : deriv (gaussianJ p v) y = m*gaussianJ p v y :=
    (div_mul_cancel₀ _ (gaussianJ_pos hp v y).ne').symm
  rw [he] at hb
  change gaussianReverseSum p v (m+y) ≤ m
  apply le_of_mul_le_mul_right _ (gaussianJ_pos hp v y)
  linarith

end Selection
