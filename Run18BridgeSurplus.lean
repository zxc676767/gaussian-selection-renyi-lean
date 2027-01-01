import Run18BridgeDiagonal
import Run18BridgeTransfer
import Run18TurnMax

/-! Comparison at all deterministic offsets, before optimization over prices. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n m : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {G : Fin n → Ω → ℝ} {A : Fin n → Fin m → ℝ}

theorem bridge18_surplus (hl : Bridge18Law μ G A) (d : Fin n → ℝ) :
    surplus μ G d = turn18Value A d :=
  bridge18_transfer hl (measurable_offsetTop d)

theorem bridge18_scaled {s : ℝ} (hs : 0 ≤ s) (c : Fin n → ℝ) :
    turn18Value (bridge18Diag n s) (fun i => s*c i) =
      s * surplus (gaussianSpace n) (fun i z => z i) c := by
  unfold turn18Value surplus
  rw [← integral_mul_left]
  apply integral_congr_ae
  filter_upwards with z
  simp only [bridge18_diag, ← mul_add, turn18_top hs]

theorem bridge18_prices {D : ℝ} (hd : 0 < D) (hl : Bridge18Law μ G A)
    (he : ∀ i j, gibbs18Inc A i j ≤ D^2) (c : Fin n → ℝ) :
    surplus μ G (fun i => bridge18Scale D * c i) ≤
      bridge18Scale D * surplus (gaussianSpace n) (fun i z => z i) c := by
  rw [bridge18_surplus hl, ← bridge18_scaled (bridge18_pos hd).le]
  apply turn18_max
  intro i j
  rw [bridge18_inc,bridge18_normalize]
  split_ifs with hij
  · simp [hij,gibbs18Inc]
  exact he i j

end Selection
