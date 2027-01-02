import Run18TailCriterionFlat

/-! Uniform convergence over a changing alphabet. No distinguished
ordering of the labels is required. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {m z : ℝ} {ι : Type*} {F : Filter ι}
variable {b f : ι → ℝ} {N : ι → ℕ}

def TailCriterion18 (F : Filter ι) (N : ι → ℕ) (b f : ι → ℝ) (m : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in F, ∀ (p : Fin (N i+1) → ℝ) (j : Fin (N i+1)),
    Law p → entropy (1+b i) p = f i → (∀ k, p k ≤ p j) →
      |(1-p j)/centerlaw18R (b i)-m| < ε

theorem tailcriterion18_sufficient (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hn : ∀ᶠ i in F, 0 < N i) (ht : Tendsto (fun i => b i*log (N i)) F (𝓝 0)) :
    TailCriterion18 F N b f m := by
  intro ε hε
  exact tailmass18_uniform (N := fun i => N i+1) hp hb hm
    (Eventually.of_forall fun _ => Nat.succ_pos _) (tailcriterion18_shift hb hn ht) hε

def tailcriterion18X (n : ℕ) (u h : ℝ) := recovertail18X (1+u) h (tailcriterion18Flat n)

theorem tailcriterion18_test (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hn : ∀ᶠ i in F, 0 < N i) (ht : TailCriterion18 F N b f m) :
    Tendsto (fun i => tailcriterion18X (N i) (b i) (f i)/centerlaw18R (b i)) F (𝓝 m) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ht ε hε,hn,centerlaw18_domain hp hb hm] with i hi hi' hd
  obtain ⟨hq,he,hj⟩ := recovertail18_valid (tailcriterion18_law hi') hd.1 hd.2.1
  have hh := hi _ _ hq he hj
  rw [recovertail18Chart,recovertail18_zero,sub_sub_cancel] at hh
  rw [Real.dist_eq]
  exact hh

end Selection
