import Run18TailZoneCount
import Run18TailZoneUniform

/-! Every minimizing law on every compact positive M-region can eventually be read from one integer rule and at most one pair of profile values. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P Q : ι → Fin (n+1) → ℝ} {J L : ι → Fin (n+1)}
variable {v w : Fin n → ℝ}
variable {e : ι → ℝ} {upper : Bool}

variable {a : ℝ} {d l : ℕ} {q : Fin (n+1) → ℝ} {S : Finset (Fin n)}

theorem tailzone18_change (n : ℕ) (ε u h : ℝ)
    (ht : (tailzone18Rows n ε u h).1 ≠ (tailzone18Rows n ε u h).2) :
    tailzone18Near n (tailzone18Rows n ε u h).1 ε (centerlaw18M u h) := by
  classical
  unfold tailzone18Rows at ht ⊢
  dsimp only at ht ⊢
  split_ifs at ht ⊢ <;> first | exact (ht rfl).elim | assumption

theorem tailzone18_result (n : ℕ) [NeZero n] {ε : ℝ} (he : 0 < ε) {K : Set ℝ}
    (hK : IsCompact K) (hk : ∀ m ∈ K, 0 < m) :
    ∃ δ > (0:ℝ), ∀ u ∈ Ioo 0 δ, ∀ h, centerlaw18M u h ∈ K →
      let z := tailzone18Rows n ε u h
      tailzone18Valid n (1+u) h z ∧
      {p : Fin (n+1) → ℝ | Orbit11Opt false (1+u) h p} =
        tailtie18Orbit n z.1 (1+u) h ∪ tailtie18Orbit n z.2 (1+u) h ∧
      {p : Fin (n+1) → ℝ | Orbit11Opt false (1+u) h p}.ncard =
        tailzone18Total n z ∧
      (z.1 ≠ z.2 → tailzone18Near n z.1 ε (centerlaw18M u h)) := by
  obtain ⟨δ,hd,hδ⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (tailzone18_uniform (n:=n) he hK hk)
  refine ⟨δ,hd,?_⟩
  intro u hu h hh
  obtain ⟨ha,hv⟩ := hδ hu h hh
  exact ⟨hv,tailzone18_set ha hv,tailzone18_count ha hv,tailzone18_change n ε u h⟩

end Selection
