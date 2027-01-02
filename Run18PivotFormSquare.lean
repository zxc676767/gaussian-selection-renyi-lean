import Run18PivotFormProjection

/-! Completing the square separates the pivot variable and the residual quadratic form. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {B : PivotForm18 n} {v : Fin n → ℝ}

theorem pivotform18_square (hb : PivotForm18Sym B) (hv : B v v ≠ 0)
    (t : ℝ) (x : Fin n → ℝ) :
    B (t • v + pivotform18P B v x) (t • v + pivotform18P B v x) =
      B v v * t^2 + pivotform18Next B v x x := by
  have ho := pivotform18_orth hv x
  have ho' := (hb _ _).trans ho
  change _ = B v v * t^2 + B (pivotform18P B v x) (pivotform18P B v x)
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,ho,ho']
  ring

theorem pivotform18_split (hb : PivotForm18Sym B) (hv : B v v ≠ 0)
    (x : Fin n → ℝ) :
    B x x = B v v * (B v x / B v v)^2 + pivotform18Next B v x x := by
  have he := pivotform18_square hb hv (B v x / B v v) x
  rw [pivotform18_apply,add_comm ((B v x / B v v) • v),sub_add_cancel] at he
  exact he

end Selection
