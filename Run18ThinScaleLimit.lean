import Run18StarDecayUniform

/-! Uniform smallness of the scalar error term, with an arbitrary fixed polynomial factor. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {d k z : ℝ} {q : ℕ}

theorem thinscale18_limit (ha : a < 1/2) (s : ℝ) (q : ℕ) :
    Tendsto (fun k : ℝ => 23328*s*(k^(q*3+2)*exp (-(1-2*a)*k))) atTop (𝓝 0) := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (↑(q*3+2 : ℕ)) (1-2*a) (by linarith)
  simpa only [Real.rpow_natCast,mul_zero] using ht.const_mul (23328*s)

theorem thinscale18_small (ha : a < 1/2) (s : ℝ) (q : ℕ) (he : 0 < ε) :
    ∀ᶠ k : ℝ in atTop, 1 ≤ k ∧ 2*s*exp (-k) ≤ gaussianPhi (-1) ∧
      23328*s*(k^(q*3+2)*exp (-(1-2*a)*k)) < ε^3 := by
  have hv : Tendsto (fun k : ℝ => 2*s*exp (-k)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_exp_neg_atTop_nhds_zero.const_mul (2*s)
  filter_upwards [eventually_ge_atTop 1,hv.eventually (gt_mem_nhds (gaussianPhi_pos (-1))),
    (thinscale18_limit ha s q).eventually (gt_mem_nhds (pow_pos he 3))] with k hk ht hu
  exact ⟨hk,le_of_lt ht,hu⟩

end Selection
