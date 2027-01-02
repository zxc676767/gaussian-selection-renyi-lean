import Run18TailCostEndpoint

/-! The same envelope with an enlarged constant controls the
difference from the limiting cost on the full small interval. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y : ℝ}

def tailcost18H (y : ℝ) := (tailenv18L + |tailtay18C|) * shiftpair18F y

theorem tailcost18_h_zero : tailcost18H 0 = 0 := by
  rw [tailcost18H,shiftpair18_zero,mul_zero]

theorem tailcost18_h_cont : Continuous tailcost18H :=
  continuous_const.mul shiftpair18_continuous

theorem tailcost18_error (hb : Tendsto b F (𝓝[>] 0)) :
    ∀ᶠ i in F, ∀ y ∈ Icc (0:ℝ) (exp (-1)), |tailcost18J (b i) y| ≤ tailcost18H y := by
  filter_upwards [tailcost18_endpoint hb] with i hi
  intro y hy
  rw [tailcost18J,tailcost18H,add_mul]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (tailcost18_nonneg hy.1)]
  exact add_le_add (hi y hy) le_rfl

end Selection
