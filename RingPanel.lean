import RingBox
import RingT
import ZoneQPanel

/-! Analytic approximation on the actual (unscaled) real panels. -/
noncomputable section
open Real Polynomial Set
namespace Selection
variable {a b R A : ℝ} {f : ℝ → ℝ}

theorem ring_inverse_coord (hab : a < b) {x : ℝ} (hx : x ∈ Icc a b) :
    ∃ t : ℝ, (a+b)/2 + (b-a)/2*cos t = x ∧
      (C (2/(b-a))*(X-C ((a+b)/2)) : ℝ[X]).eval x = cos t := by
  have hp := sub_pos.mpr hab
  let u := (2*x-a-b)/(b-a)
  have h1 : -1 ≤ u := (le_div_iff₀ hp).mpr (by linarith [hx.1])
  have h2 : u ≤ 1 := (div_le_iff₀ hp).mpr (by linarith [hx.2])
  refine ⟨arccos u,?_⟩
  rw [cos_arccos h1 h2,eval_mul,eval_C,eval_sub,eval_C,eval_X]
  unfold u
  constructor <;> field_simp <;> ring

theorem RingExtension.polynomial (h : RingExtension a b R A f)
    (hab : a < b) (hr : 1 < R) (n : ℕ) :
    ∃ P : ℝ[X], P.natDegree ≤ n ∧
      ∀ x ∈ Icc a b, |f x-P.eval x| ≤ 2*A/R^n/(R-1) := by
  obtain ⟨F,hf,hb⟩ := h.pull hab.le hr
  let U : ℝ[X] := C (2/(b-a))*(X-C ((a+b)/2))
  have hu : U.natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le _)
  let g := fun t : ℝ => f ((a+b)/2 + (b-a)/2*(t/3))
  have hg (t : ℝ) : (F (ringTrace t)).re = g (3*cos t) := by
    rw [hb]
    unfold g
    rw [show 3*cos t/3 = cos t by ring]
  refine ⟨_,ringSum_degree hu n (ringCosCoeff R F),?_⟩
  intro x hx
  obtain ⟨t,hte,hx'⟩ := ring_inverse_coord hab hx
  have he : g (3*cos t) = f x := by
    unfold g
    rw [show 3*cos t/3 = cos t by ring,hte]
  rw [abs_sub_comm,ringSum_eval hx',← he]
  exact hf.cos_fit hg n t

theorem RingExtension.panel (h : RingExtension a b (7/2) (10^6) f)
    (hab : a < b) : ZoneQApprox f a b := by
  obtain ⟨P,hp,he⟩ := h.polynomial hab (by norm_num) 127
  exact ⟨P,hp,fun x hx => (he x hx).trans_eq (by norm_num)⟩

end Selection
