import Run18TailMassCluster

/-! Existence and location of subsequential limits for genuine entropy fibers. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ} {j : Fin n} {x u h r m : ℝ}

variable {ι : Type*} {F : Filter ι} {b f : ι → ℝ} {N : ι → ℕ}

theorem tailmass18_location [F.NeBot] {P : ι → Fin (n+1) → ℝ} {J : ι → Fin (n+1)}
    (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, Law (P i) ∧ entropy (1+b i) (P i) = f i ∧
      ∀ k, P i k ≤ P i (J i))
    (ht : Tendsto (fun i => tailmass18Delete (P i) (J i) (centerlaw18R (b i))) F (𝓝 p)) :
    p ∈ shiftpair18Set n m := by
  apply tailmass18_cluster _ (tailmass18_vector hp hb hm hv) ht
  filter_upwards [hv] with i hi
  exact (tailmass18_delete hi.1 (J i) (centerlaw18_radius _)).1

theorem tailmass18_compact {b f : ℕ → ℝ} {P : ℕ → Fin (n+1) → ℝ} {J : ℕ → Fin (n+1)}
    (hp : 0 < m) (hb : Tendsto b atTop (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) atTop (𝓝 m))
    (hv : ∀ᶠ i in atTop, Law (P i) ∧ entropy (1+b i) (P i) = f i ∧
      ∀ k, P i k ≤ P i (J i)) :
    ∃ p ∈ shiftpair18Set n m, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun i => tailmass18Delete (P (φ i)) (J (φ i)) (centerlaw18R (b (φ i))))
        atTop (𝓝 p) := by
  refine tailmass18_subseq (Y := fun i => tailmass18Delete (P i) (J i)
    (centerlaw18R (b i))) ?_ (tailmass18_vector hp hb hm hv)
  filter_upwards [hv] with i hi
  exact (tailmass18_delete hi.1 (J i) (centerlaw18_radius _)).1

end Selection
