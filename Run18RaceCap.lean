import Run18RaceRound

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

structure Race18Cap {ι : Type*} (l : Filter ι) (t : ι → ℝ) (S : Set ℝ) : Prop where
  trial : ∀ v ∈ S, 0 ≤ v ∧ Tendsto (fun i => min v (t i)) l (𝓝 v)
  closed : ∀ f : Filter ι, f ≤ l → f.NeBot → ∀ (u : ι → ℝ) (U : ℝ),
    0 ≤ U → Tendsto u f (𝓝 U) → (∀ᶠ i in f, u i ≤ t i) → U ∈ S

variable {ι : Type*} {l : Filter ι} {t : ι → ℝ} {T : ℝ}

theorem race18_bound (ht : Tendsto t l (𝓝 T)) : Race18Cap l t (Icc (0:ℝ) T) := by
  constructor
  · intro v hv
    have hx := (tendsto_const_nhds (x := v)).min ht
    rw [min_eq_left hv.2] at hx
    exact ⟨hv.1,hx⟩
  intro f hf hn u U hp hu he
  exact ⟨hp,le_of_tendsto_of_tendsto hu (ht.mono_left hf) he⟩

theorem race18_unbound (ht : Tendsto t l atTop) : Race18Cap l t (Ici (0:ℝ)) := by
  constructor
  · intro v hv
    refine ⟨hv,(tendsto_const_nhds (x := v)).congr' ?_⟩
    filter_upwards [ht.eventually (eventually_ge_atTop v)] with i hi using (min_eq_left hi).symm
  intro f hf hn u U hp _ _
  exact hp

end Selection
