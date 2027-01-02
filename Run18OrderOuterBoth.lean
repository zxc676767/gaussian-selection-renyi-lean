import Run18OrderOuterAway
import Run18OrderOuterAbove
import Run18OrderLevelResult

/-! For each fixed dimension both outer regions are settled on the whole open entropy range, uniformly for orders sufficiently near one. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem ordouter18_both (n : ℕ) [NeZero n] :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ h ∈ Ioo 0 (log ↑(n+1 : ℕ)), ordlevel18Ends n u h := by
  obtain ⟨ε,he,hL⟩ := ordlevel18_result n
  filter_upwards [hL,ordouter18_away n he,ordouter18_above he (ordlevel18_pos 0)]
    with u hl hf hm
  intro h hh
  rcases lt_or_ge h ε with hc|hc
  · exact hl h ⟨hh.1,hc⟩
  exact ⟨fun hx => False.elim ((hm h hc).not_le hx),fun _ => hf h ⟨hc,hh.2⟩⟩

end Selection
