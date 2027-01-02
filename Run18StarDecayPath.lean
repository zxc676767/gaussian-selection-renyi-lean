import Run18StarDecayUniform
import Run18StarDecayGrowth

/-! Moving finite alphabets. The threshold index is independent of
the law on each entropy fiber, including on its boundary faces. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {k a r u d : ℝ}

variable {ι : Type*} {F : Filter ι} {b f : ι → ℝ} {m : ℝ}

variable {N : ι → ℕ} {c : ℝ}

theorem star18_decay_path (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hl : Tendsto (fun i => b i * log (N i)) F (𝓝 c))
    (hc : 2*(c/horizon18Z)+r < 4/3) (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in F, ∀ [NeZero (N i)] (p : Fin (N i) → ℝ) (j : Fin (N i)),
      Law p → entropy (1+b i) p = f i → (∀ k, p k ≤ p j) →
      |centerlaw18K (b i)^q * (star18Cost p j - gaussianWidth p) /
        centerlaw18R (b i)^r| < ε := by
  obtain ⟨a,ha,ht⟩ := star18_slack hc
  filter_upwards [star18_growth hb hl ha,star18_decay_uniform hp hb hm ht q hε]
    with i hi hu
  intro inst p j
  exact hu _ p j hi

theorem star18_decay_tendsto [∀ i, NeZero (N i)]
    {P : ∀ i, Fin (N i) → ℝ} {J : ∀ i, Fin (N i)}
    (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hl : Tendsto (fun i => b i * log (N i)) F (𝓝 c))
    (hc : 2*(c/horizon18Z)+r < 4/3) (q : ℕ)
    (hv : ∀ᶠ i in F, Law (P i) ∧ entropy (1+b i) (P i) = f i ∧
      ∀ k, P i k ≤ P i (J i)) :
    Tendsto (fun i => centerlaw18K (b i)^q *
      (star18Cost (P i) (J i) - gaussianWidth (P i)) / centerlaw18R (b i)^r) F (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [star18_decay_path hp hb hm hl hc q hε,hv] with i hi hu
  rw [Real.dist_eq,sub_zero]
  exact hi _ _ hu.1 hu.2.1 hu.2.2

end Selection
