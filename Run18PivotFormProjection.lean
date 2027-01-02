import Mathlib.LinearAlgebra.BilinearForm.Hom
import Mathlib.LinearAlgebra.FiniteDimensional
import Mathlib.Tactic

/-! One symmetric elimination step projects away a direction with nonvanishing quadratic value. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

abbrev PivotForm18 (n : ℕ) := LinearMap.BilinForm ℝ (Fin n → ℝ)

def PivotForm18Sym (B : PivotForm18 n) : Prop := ∀ x y, B x y = B y x

variable {B : PivotForm18 n} {v : Fin n → ℝ}

def pivotform18P (B : PivotForm18 n) (v : Fin n → ℝ) :=
  LinearMap.id (R := ℝ) (M := Fin n → ℝ) -
    (B v).smulRight ((B v v)⁻¹ • v)

def pivotform18Next (B : PivotForm18 n) (v : Fin n → ℝ) : PivotForm18 n :=
  LinearMap.BilinForm.comp B (pivotform18P B v) (pivotform18P B v)

theorem pivotform18_apply (B : PivotForm18 n) (v x : Fin n → ℝ) :
    pivotform18P B v x = x - (B v x / B v v) • v := by
  simp [pivotform18P,smul_smul,div_eq_mul_inv]

theorem pivotform18_sym (hb : PivotForm18Sym B) (v : Fin n → ℝ) :
    PivotForm18Sym (pivotform18Next B v) :=
  fun _ _ => hb _ _

theorem pivotform18_orth (hv : B v v ≠ 0) (x : Fin n → ℝ) :
    B v (pivotform18P B v x) = 0 := by
  rw [pivotform18_apply,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hv,sub_self]

theorem pivotform18_kill (hv : B v v ≠ 0) : pivotform18P B v v = 0 := by
  rw [pivotform18_apply,div_self hv,one_smul,sub_self]

end Selection
