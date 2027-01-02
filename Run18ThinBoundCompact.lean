import Run18ThinBoundResult
import Run18TinyCompactUniform

/-! Uniform exclusion of intermediate supports in every ambient dimension on compact sets of positive centered masses. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem thinbound18_compact {K : Set ℝ} (hK : IsCompact K) (hp : K ⊆ Ioi 0)
    (ha : a < 1/2) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ h, centerlaw18M u h ∈ K →
      h ∈ Ioo 0 (log 2) ∧ ∀ (n : ℕ) (p : Fin (n+1) → ℝ),
      (((positiveSupport p).card-1:ℕ):ℝ) ≤ exp (a*centerlaw18K u) →
      Orbit11Opt false (1+u) h p → (positiveSupport p).card ≤ d+1 := by
  apply tinycompact18_uniform hK centerlaw18M (fun d u h =>
    h ∈ Ioo 0 (log 2) ∧ ∀ (n : ℕ) (p : Fin (n+1) → ℝ),
      (((positiveSupport p).card-1:ℕ):ℝ) ≤ exp (a*centerlaw18K u) →
      Orbit11Opt false (1+u) h p → (positiveSupport p).card ≤ d+1)
  intro G f m hk hb hn hm
  have hpos : 0 < m := hp hk
  obtain ⟨d,_,hd⟩ := thinbound18_result hpos hb hm ha
  filter_upwards [hd,centerlaw18_domain hpos hb hm,hn.eventually (eventually_ge_atTop d)]
    with i hi hh hl
  exact ⟨hh.2.1,fun n p hw ho => (hi n p hw ho).trans (Nat.succ_le_succ hl)⟩

end Selection
