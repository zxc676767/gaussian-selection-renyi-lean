import Run18TailMassRadius
import Run18CenterLawEntropy

/-! Both bounds converge to the same mass in subexponential dimension. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ} {j : Fin n} {x u h r m : ℝ}

variable {ι : Type*} {F : Filter ι} {b f : ι → ℝ} {N : ι → ℕ}

theorem tailmass18_radius (hb : Tendsto b F (𝓝[>] 0)) (hn : ∀ᶠ i in F, 0 < N i)
    (hl : Tendsto (fun i => b i*log (N i)) F (𝓝 0)) :
    Tendsto (fun i => (centerlaw18R (b i)/N i)^b i) F (𝓝 (exp (-horizon18Z))) := by
  have hh := (centerlaw18_center hb).neg.sub hl
  rw [sub_zero] at hh
  apply ((Real.continuous_exp.tendsto _).comp hh).congr'
  filter_upwards [hn] with i hi
  have hp : 0 < (N i:ℝ) := Nat.cast_pos.mpr hi
  have hr := centerlaw18_radius (b i)
  change exp (-(b i*centerlaw18K (b i))-b i*log (N i)) = _
  rw [rpow_def_of_pos (div_pos hr hp),log_div hr.ne' hp.ne',centerlaw18R,log_exp]
  congr 1
  ring

theorem tailmass18_ceiling (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) :
    Tendsto (fun i => tailmass18Hi (b i) (f i) (centerlaw18R (b i))) F (𝓝 m) := by
  have hh : Tendsto (fun i => 1-f i ^ b i) F (𝓝 centerlaw18L) :=
    (centerlaw18_power_h hp hb hm).const_sub 1
  have ht := (centerlaw18_deficit hb hm).div hh centerlaw18_pos.ne'
  rw [mul_div_cancel_right₀ _ centerlaw18_pos.ne'] at ht
  exact ht

theorem tailmass18_floor_limit (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hn : ∀ᶠ i in F, 0 < N i) (hl : Tendsto (fun i => b i*log (N i)) F (𝓝 0)) :
    Tendsto (fun i => tailmass18Floor (N i) (b i) (f i) (centerlaw18R (b i))) F (𝓝 m) := by
  have hr := tailmass18_radius hb hn hl
  have h0 := (tendsto_nhdsWithin_iff.mp hb).1
  have hd : Tendsto (fun i => 1+b i-(centerlaw18R (b i)/N i)^b i) F (𝓝 centerlaw18L) := by
    simpa only [add_zero,centerlaw18L] using (h0.const_add 1).sub hr
  have ht := ((centerlaw18_deficit hb hm).sub (h0.mul hr)).div hd centerlaw18_pos.ne'
  rw [zero_mul,sub_zero,mul_div_cancel_right₀ _ centerlaw18_pos.ne'] at ht
  exact ht

end Selection
