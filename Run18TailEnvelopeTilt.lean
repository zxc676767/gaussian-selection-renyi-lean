import Run18TailEnvelopeCurve

/-! For positive order increment the absolute entropy curvature
attains its largest value at the left endpoint of the half-line. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y : ℝ}


def tailenv18E (u t : ℝ) :=
  (√(centerlaw18K u))^3 * (u^2*centererr18R u * exp (-(u*t)))

theorem tailenv18_anti (hu : 0 < u) (ht : x ≤ t) :
    |tailenv18E u t| ≤ |tailenv18E u x| := by
  unfold tailenv18E
  simp only [abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_left ht hu.le))) (by positivity)) (by positivity)

theorem tailenv18_tilt (hb : Tendsto b F (𝓝[>] 0)) :
    ∀ᶠ i in F, ∀ t ≥ centerlaw18K (b i), |tailenv18E (b i) t| ≤ horizon18Z+1 := by
  have hl := (centererr18_tilt_limit hb (t := fun i => centerlaw18K (b i))
    (tailenv18_same hb)).abs
  rw [abs_of_pos centerlaw18_z] at hl
  filter_upwards [(tendsto_nhdsWithin_iff.mp hb).2,hl.eventually
    (gt_mem_nhds (show horizon18Z < horizon18Z+1 by linarith))] with i hi hh
  intro t ht
  exact (tailenv18_anti hi ht).trans (le_of_lt hh)

end Selection
