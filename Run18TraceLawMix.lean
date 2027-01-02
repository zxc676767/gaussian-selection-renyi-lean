import Run18TraceLawBase

/-! Convex combinations of mass parameters give the same convex combination of the full probability vectors. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem tailcurve18_mix {a b : ℝ} (hab : a+b = 1) (n : ℕ) (u x y : ℝ) :
    tailcurve18P n u (a*x+b*y) = a • tailcurve18P n u x + b • tailcurve18P n u y := by
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  cases i using Fin.cases with
  | zero =>
    simp only [tailcurve18_zero]
    linarith only [hab]
  | succ i =>
    simp only [tailcurve18_succ]
    ring

theorem tailcurve18_convex (n : ℕ) (u : ℝ) : Convex ℝ (tailcurve18Range n u) := by
  intro x hx y hy a b ha hb hab
  change a*x+b*y ∈ tailcurve18Range n u
  constructor
  · rcases ha.eq_or_lt with he|he
    · have ht : b = 1 := by linarith only [hab,he]
      simpa only [← he,ht,zero_mul,one_mul,zero_add] using hy.1
    exact add_pos_of_pos_of_nonneg (mul_pos he hx.1) (mul_nonneg hb hy.1.le)
  have hs : a*((n:ℝ)*(centerlaw18R u*x))+b*((n:ℝ)*(centerlaw18R u*y)) < (a+b)*(1/2) := by
    rw [add_mul]
    rcases ha.eq_or_lt with he|he
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx.2.le ha)
        (mul_lt_mul_of_pos_left hy.2 (by linarith only [he,hab]))
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.2 he)
      (mul_le_mul_of_nonneg_left hy.2.le hb)
  rw [hab,one_mul] at hs
  linarith only [hs]

end Selection
