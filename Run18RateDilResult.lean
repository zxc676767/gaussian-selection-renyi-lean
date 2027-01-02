import Run18RateDilScalar

/-! Summation of the common dilation formula for every converging finite vector. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem ratedil18_result {Y : ι → Fin n → ℝ} {v : Fin n → ℝ}
    (hb : Tendsto b F (𝓝[>] 0)) (hd : Tendsto g F (𝓝 1))
    (he : Tendsto (fun i => (g i-1) / ratescale18R (b i)) F (𝓝 ratedil18K))
    (hy : Tendsto Y F (𝓝 v)) :
    Tendsto (fun i => (tailtay18C * ratedil18D (b i) *
      shiftpair18Cost (fun k => Y i k / g i) - tailtay18C * shiftpair18Cost (Y i)) /
      ratescale18R (b i)) F (𝓝 (ratequant18A * ratewidth18P v)) := by
  simp only [ratewidth18P,shiftpair18Cost,Finset.mul_sum,← Finset.sum_sub_distrib,
    Finset.sum_div]
  refine tendsto_finset_sum _ fun k _ => ?_
  exact ratedil18_scalar hb hd he (tendsto_pi_nhds.mp hy k)

end Selection
