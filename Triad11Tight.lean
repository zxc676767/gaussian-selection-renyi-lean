import Triad11Move

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open MeasureTheory

variable {n : ℕ} {u v : Fin n → ℝ} {x z y d b : ℝ} {f : ℝ → ℝ}

theorem triad11_scaled_move (hb : 0 < b)
    (h : Triad11Growth (fun t => b*f t)) (hp : Law u)
    (hs : (positiveSupport u).card = 3)
    (hv : ∀ i, 0 < u i → v i ∈ Icc (-d) 0) (hy : y ∈ Icc (-d) 0)
    (hd : d ≤ 1)
    (hi : Integrable (fun x => f (supportMax hp v x-y)) (gaussianSpace n))
    (hk : Integrable (fun x => f (supportMax hp 0 x-0)) (gaussianSpace n)) :
    |(∫ x, f (supportMax hp v x-y) ∂gaussianSpace n) -
      (∫ x, f (supportMax hp 0 x-0) ∂gaussianSpace n)| ≤ 60*d/b := by
  have h1 := h.move hp hs hv hy hd (hi.const_mul b) (hk.const_mul b)
  rw [integral_mul_left,integral_mul_left,← mul_sub,abs_mul,abs_of_pos hb,mul_comm b] at h1
  exact (le_div_iff₀ hb).mpr h1

theorem triad11_scaled1 : Triad11Growth (fun t => 40*gaussianOmega t) := by
  intro x t _
  have hd := (gaussianOmega_deriv t).differentiableAt.hasDerivAt.const_mul 40
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.deriv,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<40),
    abs_of_neg (gaussianOmega_deriv_range t).2]
  linarith only [(gaussianOmega_deriv_range t).1,sq_nonneg x]

theorem triad11_scaled2 : Triad11Growth (fun t => 120*(-deriv gaussianOmega t)) := by
  intro x t _
  have hd := (gaussianOmega_second t).differentiableAt.hasDerivAt.neg.const_mul 120
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.deriv,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<120),
    abs_neg,abs_of_pos (gaussianOmega_second_pos t)]
  linarith only [gaussianOmega_second_lt_third t,sq_nonneg x]

theorem triad11_scaled3 : Triad11Growth (fun t => 30*deriv (deriv gaussianOmega) t) := by
  intro x t ht
  have h : HasDerivAt (deriv (deriv gaussianOmega)) (-sharp10G t) t := by
    rw [sharp10G_eq]
    convert gaussianOmega_third t using 1
    ring
  have hd := h.const_mul 30
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.deriv,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<30),abs_neg]
  linarith only [sharp10G_size t,(triad11_growth ht).1,sq_nonneg (|x|-1),sq_abs x,sq_nonneg x]

theorem triad11_scaled4 : Triad11Growth (fun t => 5*sharp10G t) := by
  intro x t ht
  have hd := (sharp10G_deriv t).differentiableAt.hasDerivAt.const_mul 5
  refine ⟨hd.differentiableAt,?_⟩
  rw [hd.deriv,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<5)]
  linarith only [triad11_GD_size t,(triad11_growth ht).1,sq_nonneg (|x|-1),sq_abs x,sq_nonneg x]

end Selection
