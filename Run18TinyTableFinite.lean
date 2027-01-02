import Run18RateWindowResult

/-! A common order range for the universal tables of all truncations up through the cutoff. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem tinytable18_finite (d : ℕ) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ l : ℕ, 0 < l → l ≤ d →
      ordouter18Law l 1 u (ratewindow18H l u) := by
  have he : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ k : Fin (d+1), 0 < k.val →
      ordouter18Law k.val 1 u (ratewindow18H k.val u) := by
    apply eventually_all.mpr
    intro k
    by_cases hk : 0 < k.val
    · letI : NeZero k.val := ⟨hk.ne'⟩
      exact (ratewindow18_table k.val).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => (hk h).elim
  filter_upwards [he] with u hu
  exact fun l hl hd => hu ⟨l,by omega⟩ hl

end Selection
