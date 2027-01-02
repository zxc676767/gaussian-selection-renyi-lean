import Run18RecoverTailLift

/-! Exact characterization of all attainable limits of the tail
in a fixed finite alphabet. This concerns feasibility alone. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {q : Fin n → ℝ} {a h x y w m : ℝ}

variable {ι : Type*} {F : Filter ι} {b f : ι → ℝ}

theorem recovertail18_iff [F.NeBot] (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) (y : Fin n → ℝ) :
    y ∈ shiftpair18Set n m ↔
      ∃ P : ι → Fin (n+1) → ℝ,
        (∀ᶠ i in F, Law (P i) ∧ entropy (1+b i) (P i) = f i ∧ ∀ k, P i k ≤ P i 0) ∧
        Tendsto (fun i => tailmass18Delete (P i) 0 (centerlaw18R (b i))) F (𝓝 y) := by
  constructor
  · intro hy
    exact ⟨fun i => recovertail18Lift (1+b i) (f i) m y,
      recovertail18_exact hp hb hm hy,recovertail18_limit hp hb hm hy⟩
  rintro ⟨P,hv,ht⟩
  exact tailmass18_location (P := P) (J := fun _ => 0) hp hb hm hv ht

end Selection
