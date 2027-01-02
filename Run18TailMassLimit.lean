import Run18TailMassUniform

/-! Consequences for variable and fixed alphabets. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ} {j : Fin n} {x u h r m : ℝ}

variable {ι : Type*} {F : Filter ι} {b f : ι → ℝ} {N : ι → ℕ}

theorem tailmass18_vary {P : ∀ i, Fin (N i) → ℝ} {J : ∀ i, Fin (N i)}
    (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hl : Tendsto (fun i => b i*log (N i)) F (𝓝 0))
    (hv : ∀ᶠ i in F, Law (P i) ∧ entropy (1+b i) (P i) = f i ∧
      ∀ k, P i k ≤ P i (J i)) :
    Tendsto (fun i => (1-P i (J i))/centerlaw18R (b i)) F (𝓝 m) := by
  have hn : ∀ᶠ i in F, 0 < N i :=
    Eventually.of_forall fun i => Nat.zero_lt_of_lt (J i).isLt
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hv,tailmass18_uniform hp hb hm hn hl hε] with i hi hh
  rw [Real.dist_eq]
  exact hh _ _ hi.1 hi.2.1 hi.2.2

theorem tailmass18_limit {P : ι → Fin n → ℝ} {J : ι → Fin n}
    (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, Law (P i) ∧ entropy (1+b i) (P i) = f i ∧
      ∀ k, P i k ≤ P i (J i)) :
    Tendsto (fun i => (1-P i (J i))/centerlaw18R (b i)) F (𝓝 m) := by
  refine tailmass18_vary (N := fun _ => n) (P := P) (J := J) hp hb hm ?_ hv
  simpa only [zero_mul] using (tendsto_nhdsWithin_iff.mp hb).1.mul_const (log (n:ℝ))

end Selection
