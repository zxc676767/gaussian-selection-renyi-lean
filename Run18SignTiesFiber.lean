import Run18SignMultFactor

/-! Regroup any real-valued statistic on a finite list by its distinct arguments, keeping the fiber sizes. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open Polynomial
variable {ι : Type*} {S : Finset ι} {f : ι → ℝ} {z : ℝ}

theorem signties18_fiber (T : Finset ι) (f : ι → ℝ) (g : ℝ → ℝ) :
    ∑ z ∈ T.image f, g z * (signmult18Count T f z : ℝ) = ∑ i ∈ T, g (f i) := by
  rw [← Finset.sum_fiberwise_of_maps_to' (fun i hi => Finset.mem_image_of_mem f hi) g]
  exact Finset.sum_congr rfl fun z _ => by
    rw [Finset.sum_const,nsmul_eq_mul,mul_comm,signmult18Count]

end Selection
