import Run18CrownPermit
import Run18BulkFinite

/-! Activation of the finite scalar test uniformly over entropy. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


theorem crown18_activate {L : ℝ} (hl : bin18Lambda < L) :
    ∀ᶠ k : ℝ in atTop, ∀ {n : ℕ} [NeZero n], 2 < n → barrier18K (n-1) = k →
      ray18Tau n ≤ crown18A L k ∧
      ∀ h ∈ Ioo 0 (log n), ∀ u : Fin n → ℝ, Orbit11Opt true (crown18A L k) h u → rankUpper u := by
  let D := L/2
  let R := bulk18Budget D
  have hp := bin18_lambda.trans hl
  have hd : 0 < D := half_pos hp
  have hd' : D < L := half_lt_self hp
  filter_upwards [crown18_space hp hd',crown18_order hp,crown18_permit hl R _ (exp_pos (-R))]
    with k hs ha ht
  intro n inst hn hk
  have hc := ht _ (crown18_tail hp (exp_pos (-R)) hn hk)
  apply bulk18_finite (t := barrier18Z k) hn ha.1 ha.2 hd (hs hn hk)
  rw [hk]
  exact hc

theorem crown18_parameters {L : ℝ} (hl : bin18Lambda < L) :
    ∀ᶠ j : ℕ in atTop, ray18Tau (j+3) ≤ crown18A L (barrier18K (j+2)) ∧
      ∀ h ∈ Ioo 0 (log (↑(j+3) : ℝ)), ∀ u : Fin (j+3) → ℝ,
        Orbit11Opt true (crown18A L (barrier18K (j+2))) h u → rankUpper u := by
  have hk := barrier18_K_limit.comp (tendsto_add_atTop_nat 2)
  filter_upwards [hk.eventually (crown18_activate hl)] with j hj
  exact hj (n := j+3) (by omega) rfl

end Selection
