import SpotRec
import SpotBarrier

/-! The logarithmic elasticity of the gamma ratio is strictly decreasing
between theta and one. Only log-convexity and the gamma recurrence enter. -/
noncomputable section
open Real Set
namespace Selection
variable {θ x : ℝ}

theorem spotF_range (ht : 0 < θ) (hu : θ < 1) (hx : 0 < x) :
    θ < spotF θ x ∧ spotF θ x < 1 := by
  unfold spotF
  rw [lt_div_iff₀ (add_pos hx ht), div_lt_iff₀ (add_pos hx ht)]
  constructor
  · linarith only [mul_pos ht (sub_pos.mpr hu)]
  linarith only [mul_pos hx (sub_pos.mpr hu)]

theorem spotF_anti (ht : 0 < θ) (hu : θ < 1) {y : ℝ} (hx : 0 < x) (h : x < y) :
    spotF θ y < spotF θ x := by
  unfold spotF
  rw [div_lt_div_iff₀ (add_pos (hx.trans h) ht) (add_pos hx ht)]
  linarith only [mul_pos (mul_pos ht (sub_pos.mpr hu)) (sub_pos.mpr h)]

theorem spotG_anti (ht : 0 < θ) (hu : θ < 1) {y : ℝ} (hx : 0 < x) (h : x < y) :
    spotG θ y < spotG θ x :=
  spot_shift_anti (g := spotG θ) (f := spotF θ) (fun _ ha => spotG_bounds ht hu ha)
    (fun _ ha => ht.trans (spotF_range ht hu ha).1)
    (fun _ _ ha hb => spotF_anti ht hu ha hb) (fun _ ha => spotG_rec ht ha) _ _ hx h

theorem spotG_range (ht : 0 < θ) (hu : θ < 1) (hx : 0 < x) :
    θ < spotG θ x ∧ spotG θ x < 1 := by
  have hl : θ - spotG θ x < 0 := by
    apply spot_strict_barrier (g := fun t => θ - spotG θ t) hx
    · intro t ht'
      linarith only [(spotG_bounds ht hu (hx.trans_le ht')).1,hu]
    intro t ht'
    have h := hx.trans_le ht'
    linarith only [(spotF_range ht hu h).1,spotG_rec ht h]
  have hr := (spotG_bounds ht hu (show 0 < x+1 by linarith)).2
  refine ⟨sub_neg.mp hl,?_⟩
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ x+1 by linarith)
  linarith only [spotG_rec ht hx,(spotF_range ht hu hx).2,
    mul_le_mul_of_nonneg_left hr hx.le]

theorem spotLog_facts (ht : 0 < θ) (hu : θ < 1) :
    Differentiable ℝ (spotLog θ) ∧ StrictAnti (deriv (spotLog θ)) ∧
      ∀ t, θ < deriv (spotLog θ) t ∧ deriv (spotLog θ) t < 1 := by
  refine ⟨fun t => (spotLog_deriv ht t).differentiableAt,?_,?_⟩
  · intro s t h
    rw [(spotLog_deriv ht t).deriv,(spotLog_deriv ht s).deriv]
    exact spotG_anti ht hu (exp_pos _) (exp_strictMono h)
  intro t
  rw [(spotLog_deriv ht t).deriv]
  exact spotG_range ht hu (exp_pos t)

end Selection
