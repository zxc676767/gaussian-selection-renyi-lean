import Run18TraceLawCost
import Run18TraceLawShape
import Run18TailBranchFeasible

/-! The original width profile and its centered version, with no choice of a representative orbit left over. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def tailcurve18Z (n : ℕ) (u h : ℝ) :=
  tailcurve18K u * (tailbr18W n (1+u) h/centerlaw18R u) -
    tailcurve18D u * (tailcharge18B u h/(1+u))

theorem tailcurve18_width [NeZero n] (hu : 0 < u) (hh : h ∈ Ioo 0 (log 2))
    (hy : y ∈ tailcurve18Range n u) (he : entropy (1+u) (tailcurve18P n u y) = h) :
    gaussianWidth (tailcurve18P n u y) = tailbr18W n (1+u) h :=
  tailbr18_value (NeZero.pos n) le_rfl (lt_add_of_pos_right _ hu) hh
    (tailcurve18_law hy) he (tailcurve18_pattern hy)

theorem tailcurve18_value [NeZero n] (hu : 0 < u) (hh : h ∈ Ioo 0 (log 2))
    (hy : y ∈ tailcurve18Range n u) (he : entropy (1+u) (tailcurve18P n u y) = h) :
    tailcurve18Z n u h = (n:ℝ)*tailcurve18V n u y := by
  rw [tailcurve18Z,tailcurve18V,tailcurve18A,tailcurve18_width hu hh hy he,tailcurve18_charge hu hy he]
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [mul_sub (n:ℝ),mul_left_comm (n:ℝ) (tailcurve18K u),mul_div_cancel₀ _ hn,
    mul_left_comm (n:ℝ) (tailcurve18D u),mul_div_cancel₀ _ hn]

theorem tailcurve18_mass [NeZero n] (hu : 0 < u)
    (hy : y ∈ tailcurve18Range n u) (he : entropy (1+u) (tailcurve18P n u y) = h) :
    centerlaw18M u h = ((n:ℝ)*((1+u)/centerlaw18D u))*tailcurve18C n u y := by
  have hn : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [tailcurve18_charge hu hy he,mul_comm (n:ℝ) _,mul_assoc,mul_div_cancel₀ _ hn,
    div_mul_eq_mul_div,mul_div_cancel₀ _ (by positivity : 1+u ≠ 0),
    centerlaw18M,tailcharge18B]
  simp only [div_eq_mul_inv,mul_inv]
  ring

end Selection
