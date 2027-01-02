import Run18TinyTableClass
import Run18TinyCompactResult

/-! Exact labeled minimizers and counts on a compact mass set for all dimensions up to an exponential bound, using a fixed finite table. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem tinytable18_result {K : Set ℝ} (hK : IsCompact K) (hp : K ⊆ Ioi 0)
    (ha : a < 1/6) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ h, centerlaw18M u h ∈ K →
      h ∈ Ioo 0 (log 2) ∧ ∀ n : ℕ, 0 < n →
      ((n+1:ℕ):ℝ) ≤ exp (a*centerlaw18K u) → tinytable18Law n (min n d) u h := by
  obtain ⟨d,hd,hw⟩ := tinycompact18_result hK hp ha
  refine ⟨d,hd,?_⟩
  filter_upwards [hw,tinytable18_finite d,self_mem_nhdsWithin] with u hi ht hu
  intro h hm
  obtain ⟨hh,hb⟩ := hi h hm
  refine ⟨hh,?_⟩
  intro n hn he
  letI : NeZero n := ⟨hn.ne'⟩
  have hl := lt_min hn hd
  apply tinytable18_class hu hh hl (min_le_left _ _) (ht _ hl (min_le_right _ _))
  intro p ho
  have hs : (positiveSupport p).card ≤ n+1 := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ (positiveSupport p)
  have hz := hb n p he ho
  omega

end Selection
