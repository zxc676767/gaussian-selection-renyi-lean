import Run18TailCriterionOrder
import Run18TailCriterionExponent

/-! A strict counterexample to uniform preservation at every positive
finite exponential growth rate. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {m z : ℝ} {ι : Type*} {F : Filter ι}
variable {b f : ι → ℝ} {N : ι → ℕ}

theorem tailcriterion18_break [F.NeBot] (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hn : ∀ᶠ i in F, 0 < N i) (hz : 0 < z)
    (ht : Tendsto (fun i => b i*log (N i)) F (𝓝 z)) :
    ¬ TailCriterion18 F N b f m ∧
      ∃ v ∈ Ioo (m*centerlaw18L) m,
        Tendsto (fun i => tailcriterion18X (N i) (b i) (f i)/centerlaw18R (b i)) F (𝓝 v) := by
  refine ⟨fun hc => ?_,_,tailcriterion18_strict hp hz,
    (tailcriterion18_finite hp hb hm hn hz.le).mp ht⟩
  exact hz.ne' (tendsto_nhds_unique ht ((tailcriterion18_iff hp hb hm hn).mp hc))

end Selection
