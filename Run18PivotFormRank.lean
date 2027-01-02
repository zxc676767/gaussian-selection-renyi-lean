import Run18PivotFormProjection

/-! Every nonzero pivot strictly enlarges the kernel, so its dimension gives a stopping bound. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {B : PivotForm18 n} {v : Fin n → ℝ}

theorem pivotform18_ker (hb : PivotForm18Sym B) (hv : B v v ≠ 0) :
    LinearMap.ker B < LinearMap.ker (pivotform18Next B v) := by
  constructor
  · intro x hx
    change B x = 0 at hx
    change pivotform18Next B v x = 0
    have ho : B v x = 0 := by rw [hb v x,hx,LinearMap.zero_apply]
    have he : pivotform18P B v x = x := by rw [pivotform18_apply,ho,zero_div,zero_smul,sub_zero]
    apply LinearMap.ext
    intro y
    change B (pivotform18P B v x) (pivotform18P B v y) = 0
    rw [he,hx,LinearMap.zero_apply]
  intro h
  have hp : v ∈ LinearMap.ker (pivotform18Next B v) := by
    rw [LinearMap.mem_ker]
    apply LinearMap.ext
    intro y
    change B (pivotform18P B v v) (pivotform18P B v y) = 0
    rw [pivotform18_kill hv,map_zero,LinearMap.zero_apply]
  have hz := LinearMap.mem_ker.mp (h hp)
  exact hv (by rw [hz,LinearMap.zero_apply])

theorem pivotform18_rank (hb : PivotForm18Sym B) (hv : B v v ≠ 0) :
    Module.finrank ℝ (LinearMap.ker B) <
      Module.finrank ℝ (LinearMap.ker (pivotform18Next B v)) :=
  Submodule.finrank_lt_finrank_of_lt (pivotform18_ker hb hv)

theorem pivotform18_le (B : PivotForm18 n) :
    Module.finrank ℝ (LinearMap.ker B) ≤ n := by
  simpa using (LinearMap.ker B).finrank_le

end Selection
