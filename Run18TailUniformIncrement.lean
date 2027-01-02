import Run18TailUniformDerivative
import Run18TailCostCompare

/-! An explicit increment estimate for the error away from zero. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y M a ε : ℝ}

theorem tailunif18_mean (hu : 0 < u) (ha : 0 < a) (hy : a < y)
    (hx : centerlaw18R u*y < 1) :
    ∃ t ∈ Ioo a y, tailcost18J u y - tailcost18J u a = tailunif18D u t * (y-a) := by
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (tailcost18J u) (tailunif18D u) hy
    ((tailcost18_j_cont hu hx).mono (Icc_subset_Icc ha.le le_rfl))
    (fun t ht => tailcost18_j_deriv hu (ha.trans ht.1) (tailcost18_mem hx ht.2.le))
  exact ⟨z,hz,((eq_div_iff (sub_pos.mpr hy).ne').mp he).symm⟩

theorem tailunif18_increment (hu : 0 < u) (ha : 0 < a) (hy : a < y)
    (hm : y ≤ M) (hx : centerlaw18R u*M < 1) (he : 0 < ε)
    (hd : ∀ t ∈ Icc a M, |tailunif18D u t| < ε) :
    |tailcost18J u y| ≤ |tailcost18J u a| + ε*M := by
  obtain ⟨z,hz,hh⟩ := tailunif18_mean hu ha hy (tailcost18_mem hx hm)
  rw [sub_eq_iff_eq_add'.mp hh]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (sub_pos.mpr hy)]
  exact add_le_add le_rfl (mul_le_mul (hd z ⟨hz.1.le,hz.2.le.trans hm⟩).le
    ((sub_le_self y ha.le).trans hm) (sub_pos.mpr hy).le he.le)

end Selection
