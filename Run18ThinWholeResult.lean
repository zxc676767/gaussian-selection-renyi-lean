import Run18ThinWholeBound

/-! Exact classification on every fixed initial mass interval for all dimensions in the stated exponential range, simultaneously down to zero from above. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem thinwhole18_result (ht : 0 < t) (hz : t < horizon18Z) (r : ℕ) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ h > (0:ℝ), centerlaw18M u h ≤ rung18Next (r+1) →
      h ∈ Ioo 0 (log 2) ∧ ∀ n : ℕ, 0 < n → (n:ℝ) ≤ exp (t/(2*u)) →
      tinytable18Law n (min n (r+1)) u h ∧ ∀ p : Fin (n+1) → ℝ,
      Orbit11Opt false (1+u) h p → (positiveSupport p).card ≤ r+2 := by
  filter_upwards [thinwhole18_bound ht hz r,tinytable18_finite (r+1),
    self_mem_nhdsWithin] with u hi ht' hu
  intro h hh hm
  obtain ⟨hd,hb⟩ := hi h hh hm
  refine ⟨hd,?_⟩
  intro n hn he
  letI : NeZero n := ⟨hn.ne'⟩
  have hl := lt_min hn (Nat.succ_pos r)
  refine ⟨tinytable18_class hu hd hl (min_le_left _ _) (ht' _ hl (min_le_right _ _)) ?_,
    hb n hn he⟩
  intro p ho
  have hv := hb n hn he p ho
  have hw : (positiveSupport p).card ≤ n+1 := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ (positiveSupport p)
  omega

end Selection
