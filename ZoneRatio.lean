import TiltSharp

/-! A fixed-power moment margin controls every higher power. -/
noncomputable section
open Real Set SharpGap
namespace Selection

theorem zone_ratio {F : ℝ → ℝ} (hp : ∀ t, 0 < F t) (hd : Differentiable ℝ F)
    (hd2 : Differentiable ℝ (deriv F)) {z β : ℝ} (hb : 0.23 ≤ β)
    (hm : ∀ t ∈ Ioo (-3:ℝ) 3, 0 < tiltMargin (fun u => F (z+u)) 0.23 0.091 t) :
    StrictMonoOn (fun t => deriv (fun x => F x ^ β) (z+t) / (1-0.091*t^2/2))
      (Icc (-3:ℝ) 3) := by
  let J := fun t => F (z+t)
  have hJ : Differentiable ℝ J := fun t => (tilt_translate hd z t).differentiableAt
  have h2 : Differentiable ℝ (deriv J) := by
    rw [show deriv J = fun t => deriv F (z+t) from funext fun t => (tilt_translate hd z t).deriv]
    exact fun t => (tilt_translate hd2 z t).differentiableAt
  have hY : Differentiable ℝ (fun t => F t ^ β) :=
    fun t => ((hd t).hasDerivAt.rpow_const (Or.inl (hp _).ne')).differentiableAt
  have hb' : 0 < β := by linarith
  have he (t : ℝ) : deriv (fun x => F x ^ β) (z+t) = deriv (fun x => J x ^ β) t :=
    (tilt_translate hY z t).deriv.symm
  simp_rw [he]
  have hw (t : ℝ) (ht : t ∈ Icc (-3:ℝ) 3) : 0 < 1-0.091*t^2/2 :=
    tilt_weight_pos (by norm_num) (by norm_num) ht
  apply tilt_margin_ratio (J := J) (fun _ => hp _) hJ h2 hb' hw
  intro t ht
  have h : 0 < tiltMargin J 0.23 0.091 t := hm t ht
  unfold tiltMargin at h ⊢
  linarith only [h,mul_nonneg (mul_nonneg (sub_nonneg.mpr hb)
    (sq_nonneg (deriv J t))) (hw t (Ioo_subset_Icc_self ht)).le]

end Selection
