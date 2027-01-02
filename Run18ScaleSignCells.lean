import Run18PhaseCellFtc
import Mathlib.Data.Real.Sign

/-! Integrate the signed derivative of a radial correction on either side of a crossing. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {E B : ℝ → ℝ} {a b x : ℝ}

def scalesign18K (E B : ℝ → ℝ) (x : ℝ) := Real.sign (E x) * deriv B x

theorem scalesign18_left (hab : a < b) (hb : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 B t)
    (he : ∀ t ∈ Ioo a b, E t < 0) :
    rootmass18On (scalesign18K E B) a b (B a - B b) := by
  apply phasecell18_ftc hab hb
  intro t ht
  rw [scalesign18K,Real.sign_of_neg (he t ht),neg_one_mul,neg_neg]
  exact ((hb t ⟨ht.1.le,ht.2.le⟩).differentiableAt le_rfl).hasDerivAt

theorem scalesign18_right (hab : a < b) (hb : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 B t)
    (he : ∀ t ∈ Ioo a b, 0 < E t) :
    rootmass18On (scalesign18K E B) a b (B b - B a) := by
  rw [show B b - B a = -B a - -B b by ring]
  apply phasecell18_ftc (F := fun t => -B t) hab (fun t ht => (hb t ht).neg)
  intro t ht
  rw [scalesign18K,Real.sign_of_pos (he t ht),one_mul]
  exact ((hb t ⟨ht.1.le,ht.2.le⟩).differentiableAt le_rfl).hasDerivAt.neg

end Selection
