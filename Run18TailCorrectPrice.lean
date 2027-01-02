import Run18CenterErrorResult

/-! Size of the multiplier and exponential decay of the scale
against any fixed polynomial. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P : ∀ i, Fin (N i+1) → ℝ} {J : ∀ i, Fin (N i+1)}

theorem tailcorr18_price (hb : Tendsto b F (𝓝[>] 0)) :
    Tendsto (fun i => centererr18R (b i) / √(centerlaw18K (b i))) F
      (𝓝 (2 / centerlaw18L)) := by
  have hd := ((Real.continuous_exp.tendsto _).comp (centerlaw18_center hb).neg).const_sub 1
  have ht := (quant18_x_limit.comp (centerlaw18_escape hb)).div hd centerlaw18_pos.ne'
  apply ht.congr'
  exact Eventually.of_forall fun _ => div_right_comm _ _ _

theorem tailcorr18_decay (hb : Tendsto b F (𝓝[>] 0)) (q : ℕ) :
    Tendsto (fun i => (centerlaw18K (b i))^q * centerlaw18R (b i)) F (𝓝 0) := by
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (q:ℝ) 1 zero_lt_one).comp
    (centerlaw18_escape hb)
  simpa only [Function.comp_apply,Real.rpow_natCast,neg_mul,one_mul,centerlaw18R] using hh

end Selection
