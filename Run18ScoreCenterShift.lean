import Run18CenterLawBase

/-! The shifted log probability and the shifted log odds have the same limit as the leader approaches one. -/
noncomputable section
open SharpGap MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {a h x u t y z d : ℝ}
variable {ι : Type*} {F : Filter ι} {f g : ι → ℝ}

variable {b : ι → ℝ}

theorem scorecenter18_shift (hf : Tendsto f F (𝓝 1))
    (hg : Tendsto (fun s => g s / centerlaw18R (b s)) F (𝓝 d)) (hd : 0 < d) :
    Tendsto (fun s => -log (g s) - centerlaw18K (b s)) F (𝓝 (-log d)) ∧
    Tendsto (fun s => log (f s/g s) - centerlaw18K (b s)) F (𝓝 (-log d)) := by
  have hh : ∀ᶠ s in F, 0 < g s := by
    filter_upwards [hg.eventually (lt_mem_nhds hd)] with s hs
    exact (div_pos_iff_of_pos_right (centerlaw18_radius (b s))).mp hs
  have ht : Tendsto (fun s => -log (g s) - centerlaw18K (b s)) F (𝓝 (-log d)) := by
    apply (hg.log hd.ne').neg.congr'
    filter_upwards [hh] with s hs
    rw [Real.log_div hs.ne' (centerlaw18_radius _).ne',centerlaw18R,Real.log_exp]
    ring
  refine ⟨ht,?_⟩
  have hl := (hf.log one_ne_zero).add ht
  rw [log_one,zero_add] at hl
  apply hl.congr'
  filter_upwards [hh,hf.eventually (lt_mem_nhds zero_lt_one)] with s hs hp
  rw [Real.log_div hp.ne' hs.ne']
  ring

end Selection
