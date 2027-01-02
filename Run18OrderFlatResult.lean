import Run18OrderFlatExact
import Run18OrderFlatMove

/-! One order bound works all the way down to arbitrarily small positive normalized mass. The head, number of labeled optima and stopping layers are exact. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem ordflat18_result {c : ℕ} (hc : 1 ≤ c) (hm : 0 < m) (ht : m < splitgain18Threshold c) :
    ∃ δ > (0:ℝ), ∀ u ∈ Ioc 0 δ, 0 < centerlaw18D u ∧
      ∀ h > 0, centerlaw18M u h ≤ m →
        h < log 2 ∧ Peak18Exact (c+1+1) (1+u) h ∧
          ∀ p : Fin (c+1+1) → ℝ, Orbit11Opt true (1+u) h p → TwoPattern p 1 (c+1) := by
  obtain ⟨t,hp,hb⟩ := ordflat18_base hc hm ht
  refine ⟨t,hp,fun u hu => ⟨(hb u hu).1,?_⟩⟩
  intro h hh hl
  obtain ⟨hg,hs⟩ := ordflat18_move hm hb hu hh hl
  have hn : 3 ≤ c+1+1 := by omega
  exact ⟨hg.2,ordflat18_exact hn (lt_add_of_pos_right _ hu.1) hg hs,hs⟩

end Selection
