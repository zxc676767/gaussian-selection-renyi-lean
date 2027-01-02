import Run18TailFlatLimit

/-! Promote a statement along every finer nontrivial filter to simultaneous exclusion of all counterexamples. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P Q : ι → Fin (n+1) → ℝ} {J L : ι → Fin (n+1)}
variable {v w : Fin n → ℝ}
variable {e : ι → ℝ} {upper : Bool}

variable {a : ℝ} {d l : ℕ} {q : Fin (n+1) → ℝ} {S : Finset (Fin n)}

theorem tailflat18_filter {X : Type*} [Nonempty X] {R : Prop} (B : ι → X → Prop)
    (H : ∀ (G : Filter ι) [G.NeBot], G ≤ F → ∀ z : ι → X, (∀ᶠ i in G, B i (z i)) → R) :
    ∀ᶠ i in F, ∀ x, B i x → R := by
  let G := F ⊓ 𝓟 {i | ∃ x, B i x}
  have he : ∀ᶠ i in G, ∃ x, B i x :=
    (show ∀ᶠ i in 𝓟 {i | ∃ x, B i x}, ∃ x, B i x from
      eventually_principal.mpr fun _ hi => hi).filter_mono inf_le_right
  have hf : ∀ᶠ _ in G, R := by
    rcases eq_or_neBot G with hG | hG
    · rw [hG]
      exact eventually_bot
    exact Eventually.of_forall fun _ => H G inf_le_left (fun i => Classical.epsilon (B i))
      (he.mono fun _ h => Classical.epsilon_spec h)
  filter_upwards [eventually_inf_principal.mp hf] with i hi
  exact fun x hx => hi ⟨x,hx⟩

theorem tailflat18_all (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) (n : ℕ) :
    ∀ᶠ i in F, ∀ (S : Finset (Fin n)) (p : Fin (n+1) → ℝ) (j : Fin (n+1)),
      Orbit11Opt false (1+b i) (f i) p → (∀ k, p k ≤ p j) →
      tailwidth18Y p j (b i) = fill18Pad ((1-p j)/centerlaw18R (b i)) S →
      Rung18Win n m S.card := by
  apply eventually_all.mpr
  intro S
  let B (i : ι) (z : (Fin (n+1) → ℝ) × Fin (n+1)) :=
    Orbit11Opt false (1+b i) (f i) z.1 ∧ (∀ k, z.1 k ≤ z.1 z.2) ∧
      tailwidth18Y z.1 z.2 (b i) = fill18Pad ((1-z.1 z.2)/centerlaw18R (b i)) S
  have hh : ∀ᶠ i in F, ∀ z, B i z → Rung18Win n m S.card := by
    apply tailflat18_filter
    intro G _ hG z hz
    exact tailflat18_fixed (P:=fun i => (z i).1) (J:=fun i => (z i).2)
      hp (hb.mono_left hG) (hm.mono_left hG) hz
  filter_upwards [hh] with i hi
  exact fun p j ho hj he => hi (p,j) ⟨ho,hj,he⟩

end Selection
