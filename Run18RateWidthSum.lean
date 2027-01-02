import Run18RateEndResult
import Run18ShiftPairVector

/-! Summing the scalar correction at fixed dimension. The limiting vector may lie on any face of the simplex. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def ratewidth18P (v : Fin n → ℝ) := ∑ k, ratecost18P (v k)

theorem ratewidth18_sum {Y : ι → Fin n → ℝ} {v : Fin n → ℝ}
    (hb : Tendsto b F (𝓝[>] 0)) (hy : Tendsto Y F (𝓝 v))
    (hp : ∀ᶠ i in F, ∀ k, 0 ≤ Y i k) :
    Tendsto (fun i => ((∑ k, tailcost18U (b i) (Y i k)) - tailtay18C * shiftpair18Cost (Y i)) /
      ratescale18R (b i)) F (𝓝 (ratequant18A * ratewidth18P v)) := by
  simp only [ratewidth18P,shiftpair18Cost,Finset.mul_sum,← Finset.sum_sub_distrib,
    Finset.sum_div]
  refine tendsto_finset_sum _ fun k _ => ?_
  exact rateend18_result hb (tendsto_pi_nhds.mp hy k) (hp.mono fun _ hi => hi k)

end Selection
