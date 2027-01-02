import Run18TailMassLimit
import Run18RateFixCenter

/-! Sandwich the normalized mass defect using the actual mass of the entire tail as the upper comparison radius. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def ratemass18S (p : Fin n → ℝ) (j : Fin n) (u : ℝ) :=
  (1-p j)/centerlaw18R u

theorem ratemass18_bounds (hp : Law p) (hu : 0 < u) (he : entropy (1+u) p = h)
    (j : Fin (n+1)) (hd : 0 < centerlaw18D u) :
    let S := ratemass18S p j u
    let R := centerlaw18R u
    let D := centerlaw18D u
    (-(n:ℝ)*u*R^u ≤ D*(S-centerlaw18M u h)) ∧
      D*(S-centerlaw18M u h) ≤ S*(u+(S^u-1)*R^u) := by
  dsimp only
  have hr := centerlaw18_radius u
  have hs : 0 ≤ ratemass18S p j u := div_nonneg (sub_nonneg.mpr (law_le_one hp j)) hr.le
  have hv : ratemass18S p j u * centerlaw18R u = 1-p j :=
    div_mul_cancel₀ _ hr.ne'
  have hm : centerlaw18D u * centerlaw18M u h * centerlaw18R u = 1-exp (-(u*h)) := by
    rw [centerlaw18M]
    field_simp
    ring
  have hw : centerlaw18D u * (ratemass18S p j u-centerlaw18M u h) * centerlaw18R u =
      (1+u-centerlaw18R u ^ u)*(1-p j) - (1-exp (-(u*h))) := by
    rw [mul_sub,sub_mul,hm,mul_assoc,hv,centerlaw18D]
  have hl := tailmass18_upper hp hu he j hr
  rw [Nat.add_sub_cancel] at hl
  constructor
  · apply le_of_mul_le_mul_right _ hr
    rw [hw]
    linarith only [hl]
  have hx := tailmass18_major_sum (j:=j) hp hu (le_of_eq hv.symm)
  rw [Real.mul_rpow hs hr.le] at hx
  have hy := rpow_le_self_of_le_one (hp.1 j) (law_le_one hp j) (le_add_of_nonneg_right hu.le)
  apply le_of_mul_le_mul_right _ hr
  rw [hw,mul_right_comm (ratemass18S p j u),hv]
  linarith only [hx,hy,tailmass18_sum hp hu he j]

end Selection
