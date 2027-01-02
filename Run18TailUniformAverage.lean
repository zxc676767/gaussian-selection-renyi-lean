import Run18TailUniformWeighted

/-! Average error on growing alphabets with arbitrary nonnegative
weights of positive total mass. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y M a ε : ℝ}

variable {g : ι → ℝ} {n : ℕ} {p : Fin n → ℝ} {Y : ι → Fin n → ℝ}

theorem tailunif18_average {N : ι → ℕ} {w v : ∀ i, Fin (N i) → ℝ}
    (hb : Tendsto b F (𝓝[>] 0))
    (hw : ∀ᶠ i in F, (∀ k, 0 ≤ w i k) ∧ 0 < ∑ k, w i k)
    (hv : ∀ᶠ i in F, ∀ k, v i k ∈ Icc (0:ℝ) M) :
    Tendsto (fun i => ((∑ k, w i k * tailcost18U (b i) (v i k)) -
      tailtay18C * (∑ k, w i k * shiftpair18F (v i k))) / (∑ k, w i k)) F (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hw,hv,tailunif18_weighted hb M (half_pos hε)] with i hi hh ht
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hi.2]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  exact (div_le_iff₀ hi.2).mpr (ht _ (w i) (v i) hi.1 hh)

end Selection
