import Run18ScoreCenterQuantile
import Run18ScoreCenterShift

/-! The difference of the two normalized tests converges to a strictly positive number for a limiting scaled runner-up strictly between zero and one. -/
noncomputable section
open SharpGap MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {a h x u t y z d : ℝ}
variable {ι : Type*} {F : Filter ι} {f g : ι → ℝ}

variable {b : ι → ℝ}

theorem scorecenter18_margin (hb : Tendsto b F (𝓝[>] 0)) (hf : Tendsto f F (𝓝 1))
    (hg : Tendsto (fun s => g s / centerlaw18R (b s)) F (𝓝 d)) (hd : d ∈ Ioo 0 1) :
    0 < (exp horizon18Z - 2)*(-log d) ∧
      Tendsto (fun s => scorelim18T (b s) (log (f s/g s)) - scorelim18P (-log (g s)))
        F (𝓝 ((exp horizon18Z - 2)*(-log d))) := by
  have hp := neg_pos.mpr (log_neg hd.1 hd.2)
  have he : 0 < exp horizon18Z - 2 := by
    rw [horizon18_root.2.1]
    linarith only [horizon18_root.1]
  refine ⟨mul_pos he hp,?_⟩
  obtain ⟨hz,hw⟩ := scorecenter18_shift hf hg hd.1
  have ht := ((scorecenter18_move hb hp hw).add (scorecenter18_base hb)).sub
    (scorecenter18_quant hb hp hz)
  rw [add_zero,← sub_mul] at ht
  apply ht.congr'
  filter_upwards with s
  ring

end Selection
