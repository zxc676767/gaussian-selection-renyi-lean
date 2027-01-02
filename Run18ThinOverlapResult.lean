import Run18ThinOverlapAlgebra
import Run18ThinScaleResult

/-! Uniform overlap control to arbitrary polynomial order for a diffuse tail of any allowed multiplicity, with any number of zero coordinates. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {d k z : ℝ} {q : ℕ}

theorem thinoverlap18_result (ha : a < 1/2) (hs : 1 ≤ s) (q : ℕ) (he : 0 < ε) :
    ∀ᶠ k : ℝ in atTop, ∀ (n : ℕ) [NeZero n] (p : Fin n → ℝ) (j : Fin n),
      Law p → 0 < p j → 1 ≤ ((star18Set p j).card : ℝ) →
      ((star18Set p j).card : ℝ) ≤ exp (a*k) →
      (∀ i ∈ star18Set p j, p i ≤ s*exp (-k)/((star18Set p j).card : ℝ)) →
      |k^q*(star18Cost p j - gaussianWidth p)/exp (-k)| < ε := by
  have hs' := zero_lt_one.trans_le hs
  let t := min (1/2) (ε/(4*s))
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  filter_upwards [thinscale18_result ha hs q ht,eventually_ge_atTop 1] with k hi hk
  intro n inst p j hp hj hd hb hm
  obtain ⟨z,hz,hg,hh⟩ := hi _ hd hb
  have hd' := zero_lt_one.trans_le hd
  have hv := (thinoverlap18_trigger hk hd' hs' (exp_pos _).le
    (show t ≤ 1/2 from min_le_left _ _) hh).trans_eq hg.symm
  obtain ⟨hlo,hhi⟩ := thinprice18_result hp hj hz hm hv
  exact thinoverlap18_rescale hd' (zero_le_one.trans hk) hlo hhi
    (min_le_right _ _) hs' hh

end Selection
