import Run18TinyCutRight
import Run18TinyCutCap
import Run18TinyTableResult

/-! An explicit support and table cutoff in terms of the upper mass endpoint, with equality allowed at the limiting threshold. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem tinycut18_result {K : Set ℝ} (hK : IsCompact K) (hp : K ⊆ Ioi 0)
    (ha : a < 1/6) (r : ℕ) (hr : K ⊆ Iic (rung18Next (r+1))) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ h, centerlaw18M u h ∈ K →
      h ∈ Ioo 0 (log 2) ∧ ∀ n : ℕ, 0 < n → ((n+1:ℕ):ℝ) ≤ exp (a*centerlaw18K u) →
      tinytable18Law n (min n (r+1)) u h ∧ ∀ p : Fin (n+1) → ℝ,
      Orbit11Opt false (1+u) h p → (positiveSupport p).card ≤ r+2 := by
  obtain ⟨d,_,hw⟩ := tinytable18_result hK hp ha
  filter_upwards [hw,tinycut18_right r,tinytable18_finite (r+1),self_mem_nhdsWithin]
    with u hi hx ht hu
  intro h hm
  obtain ⟨hh,hb⟩ := hi h hm
  refine ⟨hh,?_⟩
  intro n hn he
  letI : NeZero n := ⟨hn.ne'⟩
  have H := hb n hn he
  have hs (p : Fin (n+1) → ℝ) (ho : Orbit11Opt false (1+u) h p) :
      (positiveSupport p).card ≤ r+2 := by
    apply tinycut18_cap H.1 (hx h (hr hm))
    rw [← H.2.2.1]
    exact ⟨p,ho,rfl⟩
  refine ⟨?_,hs⟩
  have hl := lt_min hn (Nat.succ_pos r)
  apply tinytable18_class hu hh hl (min_le_left _ _) (ht _ hl (min_le_right _ _))
  intro p ho
  have hz : (positiveSupport p).card ≤ n+1 := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ (positiveSupport p)
  have hv := hs p ho
  omega

end Selection
