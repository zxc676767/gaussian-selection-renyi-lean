import Run18TraceChargePowers
import Run18TraceLawCost

/-! Exact derivatives of the normalized entropy charge. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def tracech18G (n : ℕ) (u y : ℝ) := (tracech18L n u y)^u - (centerlaw18R u*y)^u

def tracech18T (n : ℕ) (u y : ℝ) :=
  -(u*(tracech18L n u y)^(u-1)*((n:ℝ)*centerlaw18R u)) -
    u*(centerlaw18R u*y)^(u-1)*centerlaw18R u

theorem tracech18_d [NeZero n] (hu : 0 < u) (hy : y ∈ tailcurve18Range n u) :
    HasDerivAt (tailcurve18C n u) (tracech18G n u y) y := by
  have hr := centerlaw18_radius u
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have ht := (((tracech18_top hy (1+u)).const_sub 1).sub
    ((tracech18_bottom hy.1 u (1+u)).const_mul (n:ℝ))).div_const
      (centerlaw18R u*(n:ℝ)*(1+u))
  rw [show 1+u-1 = u by ring] at ht
  convert ht using 1
  unfold tracech18G
  field_simp
  ring

theorem tracech18_dd (hy : y ∈ tailcurve18Range n u) :
    HasDerivAt (tracech18G n u) (tracech18T n u y) y :=
  (tracech18_top hy u).sub (tracech18_bottom hy.1 u u)

end Selection
