import Run18TailCriterionTest

/-! Equal-tail limits at every finite and infinite exponential
growth rate of the number of tail labels. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {m z : ℝ} {ι : Type*} {F : Filter ι}
variable {b f : ι → ℝ} {N : ι → ℕ}

theorem tailcriterion18_finite (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hn : ∀ᶠ i in F, 0 < N i) (hz : 0 ≤ z) :
    Tendsto (fun i => b i*log (N i)) F (𝓝 z) ↔
      Tendsto (fun i => tailcriterion18X (N i) (b i) (f i)/centerlaw18R (b i))
        F (𝓝 (tailmoment18Mass m (exp (-z)))) := by
  have hq : ∀ᶠ i in F, Law (tailcriterion18Flat (N i)) := hn.mono fun _ hi => tailcriterion18_law hi
  rw [tendsto_congr' (tailcriterion18_conditional hb hn)]
  refine (tailmoment18_log (Q := fun i => tailcriterion18Flat (N i)) hb hq z).trans ?_
  exact tailmoment18_chart (Q := fun i => tailcriterion18Flat (N i)) hp hb hm hq
    (exp_le_one_iff.mpr (neg_nonpos.mpr hz))

theorem tailcriterion18_infinite (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hn : ∀ᶠ i in F, 0 < N i) (ht : Tendsto (fun i => b i*log (N i)) F atTop) :
    Tendsto (fun i => tailcriterion18X (N i) (b i) (f i)/centerlaw18R (b i))
      F (𝓝 (m*centerlaw18L)) := by
  have hq : ∀ᶠ i in F, Law (tailcriterion18Flat (N i)) := hn.mono fun _ hi => tailcriterion18_law hi
  have hl := (tailmoment18_chart (Q := fun i => tailcriterion18Flat (N i))
    hp hb hm hq zero_le_one).mp
  have ht' : Tendsto (fun i => tailmoment18K (b i) (tailcriterion18Flat (N i))) F (𝓝 0) := by
    apply (Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).congr'
    filter_upwards [hn,(tendsto_nhdsWithin_iff.mp hb).2] with i hi hu
    rw [tailmoment18_entropy (tailcriterion18_law hi) hu,tailcriterion18_log hu hi]
    rfl
  simpa only [tailcriterion18X,tailmoment18Mass,tailmoment18D,zero_mul,sub_zero,div_one] using hl ht'

end Selection
