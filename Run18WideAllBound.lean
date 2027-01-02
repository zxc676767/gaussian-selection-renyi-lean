import Run18WideAllBinary

/-! Uniform support bound for each fixed initial mass interval. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem wideall18_bound (r : ℕ) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ h > (0:ℝ), centerlaw18M u h ≤ rung18Next (r+1) →
      h ∈ Ioo 0 (log 2) ∧ ∀ n : ℕ, 0 < n →
      ∀ p : Fin (n+1) → ℝ, Orbit11Opt false (1+u) h p → (positiveSupport p).card ≤ r+2 := by
  have hp : 0 < rung18Next 1 := rung18_positive Nat.one_pos (Nat.succ_pos _)
  have hc := wideall18_compact (K:=Icc (rung18Next 1) (rung18Next (r+1))) isCompact_Icc
    (fun _ hm => hp.trans_le hm.1) r (fun _ hm => hm.2)
  filter_upwards [hc,wideall18_binary] with u hi hb
  intro h hh hm
  rcases le_total (centerlaw18M u h) (rung18Next 1) with hl|hl
  · obtain ⟨hd,hs⟩ := hb h hh hl
    refine ⟨hd,?_⟩
    intro n hn p ho
    have hx := (((hs n hn).1 p).mp ho).2.2.support_card
    omega
  obtain ⟨hd,hs⟩ := hi h ⟨hl,hm⟩
  exact ⟨hd,fun n hn => (hs n hn).2⟩

end Selection
