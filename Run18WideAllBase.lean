import Run18WideAllCompact
import Run18OrderMoveResult

/-! Binary minimizers at the first limiting mass in every dimension. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem wideall18_base :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ n : ℕ, 0 < n →
      ∀ h, centerlaw18M u h = rung18Next 1 → tailflat18Class n (1+u) h 1 := by
  have hp : 0 < rung18Next 1 := rung18_positive Nat.one_pos (Nat.succ_pos _)
  have hc := wideall18_compact (K:={rung18Next 1}) isCompact_singleton
    (Set.singleton_subset_iff.mpr hp) 0 (Set.singleton_subset_iff.mpr (mem_Iic.mpr (le_refl (rung18Next 1))))
  filter_upwards [hc,self_mem_nhdsWithin] with u hi hu
  intro n hn h hm
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨hh,hb⟩ := hi h (Set.mem_singleton_iff.mpr hm)
  apply tailflat18_class (lt_add_of_pos_right _ hu) hh Nat.one_pos
  intro p ho
  obtain ⟨l,hl,_,hw⟩ := ordmove18_pattern hu hh ho
  have hs := (hb n hn).2 p ho
  rw [hw.support_card] at hs
  have hx : l = 1 := by omega
  exact hx ▸ hw

end Selection
