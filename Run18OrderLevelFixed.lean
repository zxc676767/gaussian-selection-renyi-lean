import Run18TailRegionUniform
import Run18TailFlatResult
import Run18TailTieWindow

/-! At a positive fixed normalized mass strictly inside a cell, the exact class at that level is uniform in the entropy. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem ordlevel18_fixed [NeZero n] (hl : 0 < l) (hn : l ≤ n)
    (hm : m ∈ Ioo (rung18Next (l-1)) (rung18Next l)) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ h, centerlaw18M u h = m → tailflat18Class n (1+u) h l := by
  obtain ⟨hp,hx,hi⟩ := tailtie18_cell hl hn hm
  have ho : ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ h, centerlaw18M u h ∈ ({m} : Set ℝ) →
      tailflat18Class n (1+u) h l := by
    apply tailreg18_uniform isCompact_singleton centerlaw18M
      (fun u h => tailflat18Class n (1+u) h l)
    intro G f z hz hG hf
    rw [Set.mem_singleton_iff] at hz
    subst z
    rw [← hi]
    exact tailflat18_exact hp hx (show Tendsto (fun u : ℝ => u) G (𝓝[>] 0) from
      tendsto_id.mono_right hG) hf
  exact ho

theorem ordlevel18_mid [NeZero n] (hl : 0 < l) (hn : l ≤ n) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ h, centerlaw18M u h = tailtie18Mid (l-1) →
      tailflat18Class n (1+u) h l := by
  apply ordlevel18_fixed hl hn
  exact ⟨(tailtie18_mid _).1,by simpa only [Nat.sub_add_cancel hl] using
    (tailtie18_mid (l-1)).2⟩

end Selection
