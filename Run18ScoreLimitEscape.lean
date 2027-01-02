import Run18ScoreLimitError

/-! As the leader tends to probability one, its price gap from any other positive label tends to infinity. -/
noncomputable section
open SharpGap MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {a h x u t y z d : ℝ}
variable {ι : Type*} {F : Filter ι} {f g : ι → ℝ}

theorem scorelim18_escape {P V : ι → Fin n → ℝ} {I J : ι → Fin n}
    (hp : Tendsto (fun s => P s (I s)) F (𝓝 1))
    (hs : ∀ᶠ s in F, PriceSolution (f s) (g s) (P s) (V s) ∧
      0 < P s (I s) ∧ 0 < P s (J s) ∧ I s ≠ J s) :
    Tendsto (fun s => V s (I s)-V s (J s)) F atTop := by
  have ht := hp.const_sub 1
  rw [sub_self] at ht
  apply tendsto_atTop.2
  intro m
  filter_upwards [hs,ht.eventually (gt_mem_nhds (scoreodds18_pos m))] with s hs' hh
  obtain ⟨ho,hi,hj,hne⟩ := hs'
  have hn := gaussianPhi_strict.lt_iff_lt.mp ((ho.lowband18_pair hi hj hne).trans_lt hh)
  have hv := (div_lt_div_iff_of_pos_right (by positivity : 0 < √(2:ℝ))).mp hn
  linarith only [hv]

end Selection
