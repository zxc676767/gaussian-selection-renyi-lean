import Run18OrderSplitWhole
import Run18OrderSplitCount

/-! All maximizers beyond a fixed supercritical normalized mass, including the entire unbounded mass range through entropy log two. The root count need not be assumed to be one. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {c : ℕ}

theorem ordsplit18_result (hc : 1 ≤ c) (hm : 0 < m) (ht : splitgain18Threshold c < m) :
    ∃ δ > (0:ℝ), ∀ u ∈ Ioo 0 δ, ∀ h ∈ Ioc 0 (log 2), m ≤ centerlaw18M u h →
      let N := c+1+1
      let d := run18First N (1+u) h
      let k := run18Weight N 1 1 (1+u) h d
      ordsplit18All c u h ∧ 0 < k ∧ (tailsplit18Roots c (1+u) h).ncard = k ∧
        {p : Fin (c+1+1) → ℝ | Orbit11Opt true (1+u) h p}.ncard = N*(c+1)*k := by
  obtain ⟨δ,hd,hf⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (ordsplit18_whole hc hm ht)
  refine ⟨δ,hd,?_⟩
  intro u hu h hh hl
  have hs := hf hu h hh hl
  have hb := (run18_least (lt_add_of_pos_right (1:ℝ) hu.1) (ordmax18_domain hc hh)).1.1.2
  exact ⟨hs,ordsplit18_count hc hu.1 hh hs hb⟩

end Selection
