import Run18TailCostBase
import Run18TailMassDelete
import Run18TailChargeTop

/-! The omitted atom is arbitrary. No ordering of the remaining
alphabet is used in the exact charge identity. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

def tailcharge18B (u h : ℝ) := (1-exp (-(u*h))) / centerlaw18R u

def tailcharge18E (p : Fin (n+1) → ℝ) (j : Fin (n+1)) (u h : ℝ) :=
  (∑ k, tailcost18C u (tailmass18Delete p j (centerlaw18R u) k)) - tailcharge18B u h

theorem tailcharge18_atom (u : ℝ) (hx : 0 ≤ x) :
    centerlaw18R u * tailcost18C u (x / centerlaw18R u) = (1+u)*x - x^(1+u) := by
  have hr := centerlaw18_radius u
  have he : centerlaw18R u * (centerlaw18R u)^u * (x/centerlaw18R u)^(1+u) =
      x^(1+u) := by
    rw [show centerlaw18R u * (centerlaw18R u)^u = (centerlaw18R u)^(1+u) by
      rw [rpow_add hr,rpow_one]]
    rw [←Real.mul_rpow hr.le (div_nonneg hx hr.le),mul_div_cancel₀ _ hr.ne']
  rw [tailcost18C,mul_sub,mul_left_comm _ (1+u),mul_div_cancel₀ _ hr.ne',←mul_assoc,he]

end Selection
