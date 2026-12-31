import Triad11Growth
import Triad11Envelope

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open MeasureTheory

variable {n : ℕ} {u v : Fin n → ℝ} {x z y d : ℝ} {f : ℝ → ℝ}

theorem Triad11Growth.step (h : Triad11Growth f) (hz : |z-x| ≤ d) (hd : d ≤ 1) :
    |f z-f x| ≤ (42+6*x^2)*d := by
  have h1 : ∀ t, DifferentiableAt ℝ f t := fun t => (h t t (by simp)).1
  have h2 (a b : ℝ) (hab : a < b) (ha : x-d ≤ a) (hb : b ≤ x+d)
      (hs : b-a ≤ d) : |f b-f a| ≤ (42+6*x^2)*d := by
    obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f (deriv f) hab
      (fun t _ => (h1 t).continuousAt.continuousWithinAt) (fun t _ => (h1 t).hasDerivAt)
    have hh := (h x t (abs_le.mpr ⟨by linarith only [ht.1,ha,hd],
      by linarith only [ht.2,hb,hd]⟩)).2
    rw [he,abs_div,abs_of_pos (sub_pos.mpr hab)] at hh
    exact ((div_le_iff₀ (sub_pos.mpr hab)).mp hh).trans
      (mul_le_mul_of_nonneg_left hs (by positivity))
  have hd' := (abs_nonneg _).trans hz
  rw [abs_le] at hz
  rcases lt_trichotomy x z with hlt|rfl|hlt
  · exact h2 _ _ hlt (by linarith) (by linarith) hz.2
  · rw [sub_self,abs_zero];positivity
  rw [abs_sub_comm]
  exact h2 _ _ hlt (by linarith) (by linarith) (by linarith)

theorem Triad11Growth.move (h : Triad11Growth f) (hp : Law u)
    (hs : (positiveSupport u).card = 3)
    (hv : ∀ i, 0 < u i → v i ∈ Icc (-d) 0) (hy : y ∈ Icc (-d) 0)
    (hd : d ≤ 1)
    (hi : Integrable (fun x => f (supportMax hp v x-y)) (gaussianSpace n))
    (hk : Integrable (fun x => f (supportMax hp 0 x-0)) (gaussianSpace n)) :
    |(∫ x, f (supportMax hp v x-y) ∂gaussianSpace n) -
      (∫ x, f (supportMax hp 0 x-0) ∂gaussianSpace n)| ≤ 60*d := by
  obtain ⟨hm,he⟩ := triad11_major hs
  have hd' : 0 ≤ d := by linarith only [hy.1,hy.2]
  rw [← integral_sub hi hk]
  apply abs_integral_le_integral_abs.trans
  rw [← he,← integral_mul_right]
  apply integral_mono (hi.sub' hk).abs (hm.mul_const d)
  intro x
  dsimp only
  rw [sub_zero]
  exact (h.step (triad11_move_max hp hv hy x) hd).trans
    (mul_le_mul_of_nonneg_right (triad11_major_max hp x) hd')

end Selection
