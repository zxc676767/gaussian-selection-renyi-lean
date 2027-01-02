import Run18RateShapeBase

/-! Recover the displacement in the original entropy coordinate from a negligible displacement of the dilated mass. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem ratetie18_transfer (hb : Tendsto b F (𝓝[>] 0))
    (hw : Tendsto (fun i => (ratedil18M (b i) (f i)-m) / ratescale18R (b i)) F (𝓝 0)) :
    Tendsto (fun i => (centerlaw18M (b i) (f i)-m) / ratescale18R (b i)) F
      (𝓝 (ratedil18K*m)) := by
  have ht := (hw.mul (ratedil18_d hb)).add ((ratedil18_shift hb).mul_const m)
  rw [zero_mul,zero_add] at ht
  apply ht.congr'
  filter_upwards [(ratedil18_d hb).eventually (lt_mem_nhds zero_lt_one)] with i hi
  have hd : 0 < ratedil18D (b i) := hi
  rw [ratedil18M,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,
    sub_mul,div_mul_cancel₀ _ hd.ne']
  ring

theorem ratetie18_exp (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hf : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (ha : Tendsto (fun i => (log (ratedil18M (b i) (f i)) - log m) /
      ratescale18R (b i)) F (𝓝 0)) :
    Tendsto (fun i => (centerlaw18M (b i) (f i)-m) / ratescale18R (b i)) F
      (𝓝 (ratedil18K*m)) := by
  have hw := rateshape18_m hb hf
  apply ratetie18_transfer hb
  have ht := ratescale18_comp_zero (Real.differentiableAt_exp) (hw.log hp.ne') ha
  apply ht.congr'
  filter_upwards [hw.eventually (lt_mem_nhds hp)] with i hi
  rw [exp_log hi,exp_log hp]

end Selection
