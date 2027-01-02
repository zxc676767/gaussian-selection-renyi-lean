import Run18PhaseHalfWinners

/-! Any admissible triple label supplies at most half its stationary count rounded up. Zero, one and two stationary points permit at most one winning angle. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F G W g : ℝ → ℝ} {a b x z : ℝ} {upper : Bool}
open MeasureTheory
variable {v y : ℝ}

theorem phasehalf18_result [NeZero n] (ha : 1 < α) (hh : h ∈ Icc 0 (log n))
    (hs : Orbit11Strip upper n k l m h) (hl : 0 < l) :
    phaseexact18Count upper n k l m α h ≤ (↑((⌊phaseexact18N k l m α h⌋₊ + 1) / 2 : ℕ) : ℝ) ∧
    (phaseexact18N k l m α h ≤ 2 → (rootmoment18Angles α hs : Set ℝ).Subsingleton) := by
  have hc := phasehalf18_winners ha hs hl
  refine ⟨?_,?_⟩
  · rw [phaseexact18_opt_angles ha hh hs]
    exact Nat.cast_le.mpr hc
  intro he
  have hN : ⌊phaseexact18N k l m α h⌋₊ ≤ 2 := by
    have ht := Nat.floor_mono he
    norm_num at ht
    exact ht
  have hcard : (rootmoment18Angles α hs).card ≤ 1 := by omega
  exact fun _ hx _ hy => Finset.card_le_one.mp hcard _ hx _ hy

end Selection
