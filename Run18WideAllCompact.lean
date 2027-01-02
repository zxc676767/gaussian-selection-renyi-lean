import Run18WideExcludeResult
import Run18ThinTableGap
import Run18ThinTableClass

/-! The forbidden support gap and the large-support exclusion overlap. This gives the complete finite table simultaneously in every dimension on a compact positive interval. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem wideall18_compact {K : Set ℝ} (hK : IsCompact K) (hp : K ⊆ Ioi 0)
    (r : ℕ) (hr : K ⊆ Iic (rung18Next (r+1))) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ h, centerlaw18M u h ∈ K →
      h ∈ Ioo 0 (log 2) ∧ ∀ n : ℕ, 0 < n →
      tinytable18Law n (min n (r+1)) u h ∧ ∀ p : Fin (n+1) → ℝ,
      Orbit11Opt false (1+u) h p → (positiveSupport p).card ≤ r+2 := by
  filter_upwards [thintable18_gap hK hp (show (49:ℝ)/100 < 1/2 by norm_num) r hr,
    wideexclude18_result hK hp,tinytable18_finite (r+1),self_mem_nhdsWithin] with u hi he ht hu
  intro h hm
  obtain ⟨hd,hb⟩ := hi h hm
  refine ⟨hd,?_⟩
  intro n hn
  letI : NeZero n := ⟨hn.ne'⟩
  have hs : ∀ p : Fin (n+1) → ℝ, Orbit11Opt false (1+u) h p →
      (positiveSupport p).card ≤ r+2 := fun p ho =>
    (hb n hn p ho).resolve_right (not_lt_of_ge (he h hm n p ho).le)
  have hl := lt_min hn (Nat.succ_pos r)
  refine ⟨tinytable18_class hu hd hl (min_le_left _ _) (ht _ hl (min_le_right _ _)) ?_,hs⟩
  intro p ho
  have hv := hs p ho
  have hw : (positiveSupport p).card ≤ n+1 := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ (positiveSupport p)
  omega

end Selection
