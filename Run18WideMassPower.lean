import Run18WideIndexLimit

/-! Below saturation the power of the comparison radius has an explicit limiting value. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem widemass18_power (hb : Tendsto b F (𝓝[>] 0))
    (hn : ∀ᶠ i in F, 0 < N i)
    (hw : Tendsto (fun i => wideindex18W (N i) (centerlaw18K (b i))) F (𝓝 x))
    (hx : x < 11/10) :
    Tendsto (fun i => (centerlaw18R (b i)/N i)^b i) F
      (𝓝 (exp (-(horizon18Z*(1+x^2))))) := by
  have ht := (centerlaw18_center hb).neg.sub (wideindex18_limit hb hn hw hx)
  rw [show -horizon18Z-horizon18Z*x^2 = -(horizon18Z*(1+x^2)) by ring] at ht
  refine ((Real.continuous_exp.tendsto _).comp ht).congr' ?_
  filter_upwards [hn] with i hi
  have hp : 0 < (N i:ℝ) := Nat.cast_pos.mpr hi
  have hr := centerlaw18_radius (b i)
  change exp (-(b i*centerlaw18K (b i))-b i*log (N i)) = _
  rw [rpow_def_of_pos (div_pos hr hp),log_div hr.ne' hp.ne',centerlaw18R,log_exp]
  congr 1
  ring

end Selection
