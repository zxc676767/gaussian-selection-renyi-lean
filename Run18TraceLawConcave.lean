import Run18TraceLawMix
import Run18TraceLawCost
import WidthContinuity

/-! The normalized true width is concave in the physical follower mass. This uses no smoothness assumption about optimal prices. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem tailcurve18_K_nonneg (u : ℝ) : 0 ≤ tailcurve18K u := pow_nonneg (sqrt_nonneg _) _

theorem tailcurve18_concave (n : ℕ) (u : ℝ) :
    ConcaveOn ℝ (tailcurve18Range n u) (tailcurve18A n u) := by
  refine ⟨tailcurve18_convex n u,?_⟩
  intro x hx y hy a b ha hb hab
  have hw : ConcaveOn ℝ {p : Fin (n+1) → ℝ | Law p} gaussianWidth :=
    width_concaveOn (canonical_scores _).1 (canonical_scores _).2.1
  have ht := hw.2 (tailcurve18_law hx) (tailcurve18_law hy) ha hb hab
  rw [← tailcurve18_mix hab] at ht
  simp only [smul_eq_mul] at ht ⊢
  have he := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right ht (centerlaw18_radius u).le)
      (Nat.cast_nonneg (α:=ℝ) n)) (tailcurve18_K_nonneg u)
  unfold tailcurve18A
  exact le_trans (le_of_eq (by ring)) he

end Selection
