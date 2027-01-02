import Run18PivotChoiceList

/-! Failure of every pair-sum trial forces every entry of the symmetric form to vanish. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {B : PivotForm18 n} {v : Fin n → ℝ}

theorem pivotchoice18_basis (x : Fin n → ℝ) :
    ∑ i, x i • pivotchoice18Unit i = x := by
  ext j
  simp [Finset.sum_apply,pivotchoice18Unit,Pi.single_apply]

theorem pivotchoice18_entry (hb : PivotForm18Sym B) (h : pivotchoice18Pick B = none)
    (i j : Fin n) : B (pivotchoice18Unit i) (pivotchoice18Unit j) = 0 := by
  have he (r s : Fin n) := pivotchoice18_none h _ (pivotchoice18_mem r s)
  have hd (r : Fin n) : B (pivotchoice18Unit r) (pivotchoice18Unit r) = 0 := by
    have ht := he r r
    simp only [map_add,LinearMap.add_apply] at ht
    linarith
  have ht := he i j
  simp only [map_add,LinearMap.add_apply,hd] at ht
  linarith [hb (pivotchoice18Unit i) (pivotchoice18Unit j)]

theorem pivotchoice18_zero (hb : PivotForm18Sym B) (h : pivotchoice18Pick B = none)
    (x y : Fin n → ℝ) : B x y = 0 := by
  rw [← pivotchoice18_basis x,← pivotchoice18_basis y]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    pivotchoice18_entry hb h,mul_zero,Finset.sum_const_zero]

end Selection
