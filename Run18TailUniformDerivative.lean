import Run18TailTaylorResult
import Run18TailEnvelopeSelect

/-! Uniform smallness of the derivative of the error on each
closed positive interval. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y M a ε : ℝ}

def tailunif18D (u t : ℝ) := tailtay18T u (-log t) - (log t)^2 * tailtay18C

theorem tailunif18_deriv (hb : Tendsto b F (𝓝[>] 0))
    (ha : 0 < a) (hm : a ≤ M) (he : 0 < ε) :
    ∀ᶠ i in F, ∀ t ∈ Icc a M, |tailunif18D (b i) t| < ε := by
  refine tailenv18_select (s:=fun _ => Icc a M)
    (p:=fun i t => |tailunif18D (b i) t| < ε)
    (fun _ => ⟨a,le_rfl,hm⟩) ?_
  intro g hg
  have ht := (tailtay18_compact hb ha (g:=g) (M:=M) (Eventually.of_forall hg)).abs
  rw [abs_zero] at ht
  exact ht.eventually (gt_mem_nhds he)

end Selection
