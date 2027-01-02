import Run18ThinBandExponent
import Run18ThinTableResult
import Run18OrderMoveResult

/-! At the first limiting mass the binary class remains the only minimizing class over the entire dimension range. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem thinband18_compact {K : Set ℝ} (hK : IsCompact K) (hp : K ⊆ Ioi 0)
    (ht : t < horizon18Z) (r : ℕ) (hr : K ⊆ Iic (rung18Next (r+1))) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ h, centerlaw18M u h ∈ K →
      h ∈ Ioo 0 (log 2) ∧ ∀ n : ℕ, 0 < n → (n:ℝ) ≤ exp (t/(2*u)) →
      tinytable18Law n (min n (r+1)) u h ∧ ∀ p : Fin (n+1) → ℝ,
      Orbit11Opt false (1+u) h p → (positiveSupport p).card ≤ r+2 := by
  obtain ⟨a,ha,he⟩ := thinband18_exponent ht
  filter_upwards [thintable18_result hK hp ha r hr,he] with u hi hu
  exact fun h hm => ⟨(hi h hm).1,fun n hn hx =>
    (hi h hm).2 n hn (hx.trans (exp_le_exp.mpr hu.le))⟩

theorem thinband18_base (ht : t < horizon18Z) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ n : ℕ, 0 < n → (n:ℝ) ≤ exp (t/(2*u)) →
      ∀ h, centerlaw18M u h = rung18Next 1 → tailflat18Class n (1+u) h 1 := by
  have hp : 0 < rung18Next 1 := rung18_positive Nat.one_pos (Nat.succ_pos _)
  have hc := thinband18_compact (K:={rung18Next 1}) isCompact_singleton
    (Set.singleton_subset_iff.mpr hp) ht 0 (Set.singleton_subset_iff.mpr (mem_Iic.mpr (le_refl (rung18Next 1))))
  filter_upwards [hc,self_mem_nhdsWithin] with u hi hu
  intro n hn he h hm
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨hh,hb⟩ := hi h (Set.mem_singleton_iff.mpr hm)
  apply tailflat18_class (lt_add_of_pos_right _ hu) hh Nat.one_pos
  intro p ho
  obtain ⟨l,hl,_,hw⟩ := ordmove18_pattern hu hh ho
  have hs := (hb n hn he).2 p ho
  rw [hw.support_card] at hs
  have hx : l = 1 := by omega
  exact hx ▸ hw

end Selection
