import Run18TailCostCompare
import Run18TailEnvelopeResult

/-! Turn the derivative envelope into an explicit value bound on
the whole closed interval, including zero mass. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y : ℝ}

theorem tailcost18_small (hu : 0 < u) (hx : centerlaw18R u*exp (-1) < 1)
    (he : ∀ y ∈ Ioc (0:ℝ) (exp (-1)),
      |tailtay18T u (-log y)| ≤ tailenv18L * (log y)^2)
    (hy : y ∈ Icc (0:ℝ) (exp (-1))) :
    |tailcost18U u y| ≤ tailenv18L * shiftpair18F y := by
  rcases hy.1.eq_or_lt with h|h
  · subst y
    rw [tailcost18_zero hu,shiftpair18_zero,abs_zero,mul_zero]
  obtain ⟨t,ht,hh⟩ := tailcost18_compare hu h (tailcost18_mem hx hy.2)
  have hl := ht.2.trans_le hy.2
  have hl' : log t < -1 := (log_lt_iff_lt_exp ht.1).mpr hl
  have hs : 0 < (log t)^2 := sq_pos_of_ne_zero (by linarith only [hl'])
  apply le_of_mul_le_mul_right _ hs
  rw [←hh]
  calc
    _ ≤ shiftpair18F y * (tailenv18L * (log t)^2) :=
      mul_le_mul_of_nonneg_left (he t ⟨ht.1,hl.le⟩) (tailcost18_nonneg h.le)
    _ = _ := by ring

theorem tailcost18_endpoint (hb : Tendsto b F (𝓝[>] 0)) :
    ∀ᶠ i in F, ∀ y ∈ Icc (0:ℝ) (exp (-1)),
      |tailcost18U (b i) y| ≤ tailenv18L * shiftpair18F y := by
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,tailcost18_lt hb (exp (-1)),
    tailenv18_endpoint hb] with i hi hx he
  exact fun _ hy => tailcost18_small hi hx he hy

end Selection
