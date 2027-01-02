import Orbit11Direct

/-! The radius tends to infinity at the left of the compactification endpoint and has the stated Jacobian. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open ProbabilityTheory MeasureTheory
variable {a b x t : ℝ}

variable {p q : ℝ → ℝ} {c : ℝ}

theorem scalelimit18_top : Tendsto orbit11Lift (𝓝[<] (1:ℝ)) atTop := by
  apply tendsto_atTop.2
  intro y
  let b := max 1 y
  have hb : 0 < b := zero_lt_one.trans_le (le_max_left _ _)
  have hu := orbit11_unit hb
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hu.2),
    self_mem_nhdsWithin] with t ht ht'
  have hx : t ∈ Ioo (0:ℝ) 1 := ⟨hu.1.trans ht,ht'⟩
  exact (le_max_right 1 y).trans (le_of_not_gt
    (fun e => (not_lt_of_ge (le_of_lt ht)) ((orbit11_lift_lt hx hb).mp e)))

theorem scalelimit18_lift (ht : t < 1) :
    HasDerivAt orbit11Lift ((1+orbit11Lift t)^2) t := by
  have h := (hasDerivAt_id' t).div ((hasDerivAt_id' t).const_sub 1) (sub_pos.mpr ht).ne'
  unfold orbit11Lift
  convert h using 1
  field_simp [(sub_pos.mpr ht).ne']

end Selection
