import Run18RateFixOperations
import Run18RateScaleRatio

/-! A moving positive tail mass raised to the order increment differs from one by less than the displacement scale. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem ratemass18_power (hb : Tendsto b F (𝓝[>] 0)) (hp : 0 < m)
    (hg : Tendsto g F (𝓝 m)) :
    RateFix18 F b (fun i => (g i)^(b i)) 1 := by
  have hl := hg.log hp.ne'
  have ht := (tendsto_nhdsWithin_iff.mp hb).1.mul hl
  have hv := (ratescale18_div hb).mul hl
  rw [zero_mul] at ht hv
  have he : RateFix18 F b (fun i => b i * log (g i)) 0 := by
    refine ⟨ht,hv.congr' ?_⟩
    filter_upwards with i
    rw [sub_zero,div_mul_eq_mul_div]
  have h := he.exp
  rw [exp_zero] at h
  apply h.congr
  filter_upwards [hg.eventually (lt_mem_nhds hp)] with i hi
  rw [Real.rpow_def_of_pos hi,mul_comm]

end Selection
