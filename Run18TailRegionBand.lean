import Run18TailRegionLocal

/-! Uniform exclusion of any collection of forbidden multiplicities, including on compact regions containing transitions. -/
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

theorem tailreg18_allowed (n : ℕ) {K : Set ℝ} (hK : IsCompact K) (A : ℕ → Prop)
    (hp : ∀ m ∈ K, 0 < m)
    (ha : ∀ m ∈ K, ∀ l, Rung18Win n m l → A l) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ h, centerlaw18M u h ∈ K →
      ∀ p : Fin (n+1) → ℝ, Orbit11Opt false (1+u) h p → ∃ l, A l ∧ TwoPattern p 1 l := by
  apply tailreg18_uniform hK centerlaw18M
  intro G f m hm hG hg
  have hb : Tendsto (fun u : ℝ => u) G (𝓝[>] 0) := tendsto_id.mono_left hG
  filter_upwards [tailflat18_support (hp m hm) hb hg n] with u hu
  intro p ho
  obtain ⟨l,hl,ht⟩ := hu p ho
  exact ⟨l,ha m hm l hl,ht⟩

theorem tailreg18_band [NeZero n] {x y : ℝ} (h1 : 0 < x) (hl : x ≤ y)
    (hx : tailflat18Off n x) (hy : tailflat18Off n y) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ h, centerlaw18M u h ∈ Icc x y →
      ∀ p : Fin (n+1) → ℝ, Orbit11Opt false (1+u) h p → ∃ j,
        j ∈ Icc (rung18Index n x) (rung18Index n y) ∧ TwoPattern p 1 j := by
  apply tailreg18_allowed n isCompact_Icc _ (fun _ hm => h1.trans_le hm.1)
  intro m hm j hj
  constructor
  · rcases hm.1.eq_or_lt with he|he
    · subst m
      exact (tailflat18_unique h1 hx hj).ge
    exact rung18_monotone h1 he (rung18_first (NeZero.pos n) h1) hj
  rcases hm.2.eq_or_lt with he|he
  · subst m
    exact (tailflat18_unique (h1.trans_le hl) hy hj).le
  exact rung18_monotone (h1.trans_le hm.1) he hj
    (rung18_first (NeZero.pos n) (h1.trans_le hl))

end Selection
