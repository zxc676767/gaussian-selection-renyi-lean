import Run18TraceLawConcave
import Run18TraceLawProfile
import Run18TraceLawRange
import Run18TraceLawDifference

/-! A concave uncentered objective, explicit correction and one-sided approximation on the same physical interval. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem tailcurve18_result (n : ℕ) [NeZero n] (u : ℝ) :
    ConcaveOn ℝ (tailcurve18Range n u) (tailcurve18A n u) ∧
    ∀ y ∈ tailcurve18Range n u,
      Law (tailcurve18P n u y) ∧ TwoPattern (tailcurve18P n u y) 1 n ∧
      tailcurve18V n u y ≤ tailcurve18U n u y ∧
      tailcurve18U n u y - tailcurve18V n u y =
        tailcurve18K u * ((star18Cost (tailcurve18P n u y) 0 - gaussianWidth (tailcurve18P n u y))
          / centerlaw18R u / (n:ℝ)) := by
  refine ⟨tailcurve18_concave n u,?_⟩
  intro y hy
  exact ⟨tailcurve18_law hy,tailcurve18_pattern hy,tailcurve18_above hy,
    by rw [tailcurve18_star hy,tailcurve18_gap n u y (NeZero.pos n)]⟩

theorem tailcurve18_order (n l : ℕ) (u h : ℝ) (hk : 0 < centerlaw18K u) :
    tailcurve18Z n u h ≤ tailcurve18Z l u h ↔ tailbr18W n (1+u) h ≤ tailbr18W l (1+u) h := by
  have hc : 0 < tailcurve18K u := pow_pos (sqrt_pos.mpr hk) _
  rw [tailcurve18Z,tailcurve18Z,sub_le_sub_iff_right,mul_le_mul_iff_of_pos_left hc,
    div_le_div_iff_of_pos_right (centerlaw18_radius _)]

end Selection
