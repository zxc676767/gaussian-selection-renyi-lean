import LocalCutArea
import MomentZoneDerivative
import MomentZoneDeterminant

/-! Moments in a common Mills coordinate. All three integrals are
normalized, even when the underlying products live on different faces. -/
noncomputable section
open Real MeasureTheory Set
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ}

def nearDensity (p v : Fin n → ℝ) (x t : ℝ) :=
  gaussianK p v (t-x) * gaussianOmega t / gaussianJ p v (-x)

def nearSecond (p v : Fin n → ℝ) (x : ℝ) :=
  deriv (deriv (gaussianJ p v)) (-x) / gaussianJ p v (-x)

theorem nearSecond_continuous (hp : Law p) (v : Fin n → ℝ) :
    Continuous (nearSecond p v) :=
  ((gaussianJ_thrice hp v).continuous.comp continuous_neg).div
    ((gaussianJ_differentiable hp v).continuous.comp continuous_neg)
    (fun _ => (gaussianJ_pos hp v _).ne')

theorem nearSecond_eq (hp : Law p) (v : Fin n → ℝ) (x : ℝ) :
    deriv (gaussianM p v) x = (gaussianM p v x)^2 - nearSecond p v x :=
  (gaussianM_hasDerivAt hp (gaussianJ_twice hp v) x).deriv

theorem nearKernel (hp : Law p) (v : Fin n → ℝ) : MomentZoneKernel (gaussianK p v) :=
  ⟨(continuous_iff_continuousAt.mpr fun t => (fisher_K_deriv p v t).continuousAt).measurable,
    long_K_pos p v,gaussianJ_kernel_integrable hp v⟩

theorem near_integral {f : ℝ → ℝ} (_hp : Law p) (v : Fin n → ℝ) (x : ℝ)
    (hf : Integrable (fun t => gaussianK p v t * (gaussianOmega (t- -x) * f (t- -x)))) :
    Integrable (fun t => nearDensity p v x t * f t) ∧
    (∫ t, nearDensity p v x t * f t) =
      (∫ t, gaussianK p v t * (gaussianOmega (t- -x) * f (t- -x))) / gaussianJ p v (-x) := by
  have he : (fun t => nearDensity p v x t * f t) =
      fun t => gaussianK p v (t+ -x) * (gaussianOmega (t+ -x- -x) * f (t+ -x- -x))
        / gaussianJ p v (-x) := by
    ext t
    rw [add_sub_cancel_right]
    simp only [nearDensity,sub_eq_add_neg,div_mul_eq_mul_div,mul_assoc]
  rw [he]
  refine ⟨(hf.comp_add_right (-x)).div_const _,?_⟩
  rw [integral_div]
  exact congrArg (· / gaussianJ p v (-x)) (integral_add_right_eq_self
    (fun t => gaussianK p v t * (gaussianOmega (t- -x)*f (t- -x))) (-x))

theorem near_mass (hp : Law p) (v : Fin n → ℝ) (x : ℝ) :
    Integrable (nearDensity p v x) ∧ (∫ t, nearDensity p v x t) = 1 := by
  have h := near_integral (f := fun _ => 1) hp v x
    (by simpa only [mul_one] using gaussianJ_kernel_integrable hp v (-x))
  simp only [mul_one] at h
  exact ⟨h.1,h.2.trans (div_self (gaussianJ_pos hp v _).ne')⟩

theorem near_first (hp : Law p) (v : Fin n → ℝ) (x : ℝ) :
    Integrable (fun t => nearDensity p v x t * millsL t) ∧
    (∫ t, nearDensity p v x t * millsL t) = gaussianM p v x := by
  obtain ⟨hi,hd⟩ := momentZone_first (nearKernel hp v) (-x)
  have h := near_integral (f := millsL) hp v x hi
  rw [← hd.deriv] at h
  exact h

theorem near_second (hp : Law p) (v : Fin n → ℝ) (x : ℝ) :
    Integrable (fun t => nearDensity p v x t * millsQ t) ∧
    (∫ t, nearDensity p v x t * millsQ t) = nearSecond p v x := by
  obtain ⟨hi,hd⟩ := momentZone_second (nearKernel hp v) (-x)
  have h := near_integral (f := millsQ) hp v x hi
  rw [← hd.deriv] at h
  exact h

theorem near_q_strict : StrictMono millsQ := by
  intro x y hxy
  have h := momentZone_secant (le_refl (0:ℝ)) (millsL_pos x) hxy
  rw [momentZoneQ,if_pos rfl] at h
  apply lt_of_mul_lt_mul_right _ (millsL_pos x).le
  linarith only [h,mul_lt_mul_of_pos_left (millsL_strict hxy) (millsQ_pos x)]

theorem near_q_compare {k : ℕ} {v : Fin n → ℝ} {q w : Fin k → ℝ} {x y : ℝ}
    (hp : Law p) (hq : Law q)
    (hm : gaussianM p v x < gaussianM q w y)
    (hi : ∀ a b c : ℝ, a < b → b < c →
      nearDensity q w y a < nearDensity p v x a →
      nearDensity q w y c < nearDensity p v x c →
      nearDensity q w y b ≤ nearDensity p v x b) :
    nearSecond p v x ≤ nearSecond q w y := by
  let F := fun t => nearDensity p v x t - nearDensity q w y t
  obtain ⟨h₀,e₀⟩ := near_mass hp v x
  obtain ⟨h₁,e₁⟩ := near_first hp v x
  obtain ⟨h₂,e₂⟩ := near_second hp v x
  obtain ⟨g₀,f₀⟩ := near_mass hq w y
  obtain ⟨g₁,f₁⟩ := near_first hq w y
  obtain ⟨g₂,f₂⟩ := near_second hq w y
  have hF : Integrable F := h₀.sub g₀
  have hL : Integrable (fun t => F t * millsL t) := by
    simpa only [F,sub_mul] using h₁.sub' g₁
  have hQ : Integrable (fun t => F t * millsQ t) := by
    simpa only [F,sub_mul] using h₂.sub' g₂
  have hz : (∫ t, F t) = 0 := by
    unfold F
    rw [integral_sub h₀ g₀,e₀,f₀,sub_self]
  have hm' : (∫ t, F t * millsL t) < 0 := by
    simp only [F,sub_mul,integral_sub h₁ g₁,e₁,f₁,sub_neg]
    exact hm
  have H := tilt_line hF hL hQ hz hm' millsL_strict near_q_strict.monotone
    (fun a b c hab hbc ha hc => sub_nonneg.mpr (hi a b c hab hbc (sub_pos.mp ha) (sub_pos.mp hc)))
    (by
      intro a b c hab hbc
      have h := millsCoordinateQ_convex.convexOn.slope_mono_adjacent
        (mem_Ioi.mpr (millsL_pos a)) (mem_Ioi.mpr (millsL_pos c))
        (millsL_strict hab) (millsL_strict hbc)
      rw [div_le_div_iff₀ (sub_pos.mpr (millsL_strict hab))
        (sub_pos.mpr (millsL_strict hbc))] at h
      simpa only [millsCoordinateQ,millsX_l] using h)
  simpa only [F,sub_mul,integral_sub h₂ g₂,e₂,f₂,sub_nonpos] using H

end Selection
