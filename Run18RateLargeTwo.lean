import Run18RateConeBase
import Run18PeakPairLarge

/-! After deleting any one coordinate at least one follower remains above the original scale. This forces a lower bound on a fixed-mass tail entry. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem ratelarge18_two (j : Fin (n+1)) (hp : 0 < m) (hs : 0 < ratemass18S p j u)
    (ht : peakpair18Two p u) :
    ∃ k, m / ratemass18S p j u ≤ ratecone18T p j u m k := by
  have h : ∃ l, l ≠ j ∧ centerlaw18R u ≤ p l := by
    obtain ⟨a,d,hd,ha,hb⟩ := ht
    by_cases he : a = j
    · exact ⟨d,he ▸ hd,hb⟩
    exact ⟨a,he,ha⟩
  obtain ⟨l,hl,hp'⟩ := h
  obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hl
  have hy : 1 ≤ tailwidth18Y p j u k := by
    rw [tailwidth18Y,tailmass18Delete,hk]
    exact (one_le_div (centerlaw18_radius _)).mpr hp'
  refine ⟨k,?_⟩
  rw [ratecone18T,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_left hp.le hy) hs.le

end Selection
