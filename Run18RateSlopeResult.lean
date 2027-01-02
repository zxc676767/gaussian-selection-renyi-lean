import Run18RateSlopeVector

/-! A vanishing error can be divided by the difference of corrections for tails with a nonconstant and a constant limit. The denominator is eventually strictly positive. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {P Q : ι → Fin (n+1) → ℝ} {J L : ι → Fin (n+1)}
variable {v w : Fin n → ℝ}

def rateslope18A (v w : Fin n → ℝ) := 2 * (ratewidth18P w - ratewidth18P v)

theorem rateslope18_result {V W : ι → Fin n → ℝ}
    (hv : v ∈ shiftpair18Set n m) (hw : w ∈ shiftpair18Set n m)
    (hy : 0 < y) (he : ∀ k, w k = y) (hn : v ≠ w)
    (hV : Tendsto V F (𝓝 v)) (hW : Tendsto W F (𝓝 w))
    (hf : Tendsto f F (𝓝 0)) :
    (∀ᶠ i in F, 0 < rateslope18A (V i) (W i)) ∧
    Tendsto (fun i => f i / rateslope18A (V i) (W i)) F (𝓝 0) := by
  have hp : 0 < rateslope18A v w :=
    mul_pos (by norm_num) (sub_pos.mpr (rateslope18_strict hv hw hy he hn))
  have ht : Tendsto (fun i => rateslope18A (V i) (W i)) F (𝓝 (rateslope18A v w)) :=
    (((rateslope18_cont.tendsto w).comp hW).sub ((rateslope18_cont.tendsto v).comp hV)).const_mul 2
  refine ⟨ht.eventually (lt_mem_nhds hp),?_⟩
  simpa only [zero_div] using hf.div ht hp.ne'

end Selection
