import Run18ThinTableGap
import Run18ThinTableClass

/-! Explicit finite classification and labeled counts simultaneously up to any fixed dimension exponent below one half. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem thintable18_result {K : Set ℝ} (hK : IsCompact K) (hp : K ⊆ Ioi 0)
    (ha : a < 1/2) (r : ℕ) (hr : K ⊆ Iic (rung18Next (r+1))) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ h, centerlaw18M u h ∈ K →
      h ∈ Ioo 0 (log 2) ∧ ∀ n : ℕ, 0 < n → (n:ℝ) ≤ exp (a*centerlaw18K u) →
      tinytable18Law n (min n (r+1)) u h ∧ ∀ p : Fin (n+1) → ℝ,
      Orbit11Opt false (1+u) h p → (positiveSupport p).card ≤ r+2 := by
  filter_upwards [thintable18_gap hK hp ha r hr,tinytable18_finite (r+1),
    self_mem_nhdsWithin] with u hi ht hu
  intro h hm
  obtain ⟨hh,hb⟩ := hi h hm
  exact ⟨hh,fun n hn he => thintable18_class hu hh hn he ht (hb n hn)⟩

end Selection
