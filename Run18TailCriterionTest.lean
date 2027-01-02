import Run18TailCriterionUniform
import Run18TailMomentEntropy

/-! Read the dimension from the equal-tail test law. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {m z : ℝ} {ι : Type*} {F : Filter ι}
variable {b f : ι → ℝ} {N : ι → ℕ}

theorem tailcriterion18_conditional (hb : Tendsto b F (𝓝[>] 0))
    (hn : ∀ᶠ i in F, 0 < N i) :
    (fun i => b i*log (N i)) =ᶠ[F]
      (fun i => b i*entropy (1+b i) (tailcriterion18Flat (N i))) := by
  filter_upwards [hn,(tendsto_nhdsWithin_iff.mp hb).2] with i hi hu
  rw [tailcriterion18_log hu hi]

theorem tailcriterion18_flat_iff (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hn : ∀ᶠ i in F, 0 < N i) :
    Tendsto (fun i => b i*log (N i)) F (𝓝 0) ↔
      Tendsto (fun i => tailcriterion18X (N i) (b i) (f i)/centerlaw18R (b i)) F (𝓝 m) := by
  rw [tendsto_congr' (tailcriterion18_conditional hb hn)]
  exact tailmoment18_critical (Q := fun i => tailcriterion18Flat (N i)) hp hb hm
    (hn.mono fun _ hi => tailcriterion18_law hi)

theorem tailcriterion18_iff (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hn : ∀ᶠ i in F, 0 < N i) :
    TailCriterion18 F N b f m ↔ Tendsto (fun i => b i*log (N i)) F (𝓝 0) :=
  ⟨fun ht => (tailcriterion18_flat_iff hp hb hm hn).mpr (tailcriterion18_test hp hb hm hn ht),
    tailcriterion18_sufficient hp hb hm hn⟩

theorem tailcriterion18_single (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hn : ∀ᶠ i in F, 0 < N i) :
    TailCriterion18 F N b f m ↔
      Tendsto (fun i => tailcriterion18X (N i) (b i) (f i)/centerlaw18R (b i)) F (𝓝 m) :=
  (tailcriterion18_iff hp hb hm hn).trans (tailcriterion18_flat_iff hp hb hm hn)

end Selection
