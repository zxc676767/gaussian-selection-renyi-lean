import Run18TraceLawShape
import Run18TraceLawCost
import Run18StarBoundResult

/-! The comparison error equals the original width defect up to an explicit positive scaling. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem tailcurve18_gap (n : ℕ) (u y : ℝ) (hn : 0 < n) :
    tailcurve18U n u y - tailcurve18V n u y =
      tailcurve18K u * (((n:ℝ)*quant18W (centerlaw18R u*y) - gaussianWidth (tailcurve18P n u y))
        / centerlaw18R u/(n:ℝ)) := by
  have hn' := (Nat.cast_pos (α:=ℝ).mpr hn).ne'
  rw [tailcurve18U,tailcurve18V,tailcurve18A,sub_sub_sub_cancel_right,sub_div,sub_div,
    mul_div_assoc,mul_div_cancel_left₀ _ hn',mul_sub]

theorem tailcurve18_star (hy : y ∈ tailcurve18Range n u) :
    star18Cost (tailcurve18P n u y) 0 = (n:ℝ)*quant18W (centerlaw18R u*y) := by
  rw [← tailwidth18_binary (tailcurve18_law hy) 0 u]
  have hr := (centerlaw18_radius u).ne'
  simp only [tailwidth18Y,tailmass18Delete,Fin.zero_succAbove,tailcurve18_succ,
    mul_div_cancel₀ _ hr,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem tailcurve18_above [NeZero n] (hy : y ∈ tailcurve18Range n u) :
    tailcurve18V n u y ≤ tailcurve18U n u y := by
  apply sub_nonneg.mp
  rw [tailcurve18_gap n u y (NeZero.pos _),←tailcurve18_star hy]
  have hp : 0 < tailcurve18P n u y 0 := by
    rw [tailcurve18_zero]
    linarith only [hy.2]
  exact mul_nonneg (show 0 ≤ tailcurve18K u from pow_nonneg (sqrt_nonneg _) _) (div_nonneg
    (div_nonneg (sub_nonneg.mpr (star18_upper (tailcurve18_law hy) hp)) (centerlaw18_radius u).le)
    (Nat.cast_nonneg _))

end Selection
