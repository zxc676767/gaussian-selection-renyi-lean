import Run18ThinTableRestrict
import Run18ThinBoundCompact

/-! In arbitrary dimension, no optimal support lies strictly between an explicit finite cutoff and the exponential scale. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem thintable18_gap {K : Set ℝ} (hK : IsCompact K) (hp : K ⊆ Ioi 0)
    (ha : a < 1/2) (r : ℕ) (hr : K ⊆ Iic (rung18Next (r+1))) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ h, centerlaw18M u h ∈ K →
      h ∈ Ioo 0 (log 2) ∧ ∀ n : ℕ, 0 < n → ∀ p : Fin (n+1) → ℝ,
      Orbit11Opt false (1+u) h p → (positiveSupport p).card ≤ r+2 ∨
        exp (a*centerlaw18K u) < (((positiveSupport p).card-1:ℕ):ℝ) := by
  obtain ⟨d,hd,hw⟩ := thinbound18_compact hK hp ha
  filter_upwards [hw,tinycut18_right r,tinytable18_finite d,self_mem_nhdsWithin]
    with u hi hx ht hu
  intro h hm
  obtain ⟨hh,hb⟩ := hi h hm
  refine ⟨hh,?_⟩
  intro n hn p ho
  exact or_iff_not_imp_right.mpr fun hz =>
    thintable18_restrict hd hn hu hh (hx h (hr hm)) ht ho (hb n p (le_of_not_gt hz) ho)

end Selection
