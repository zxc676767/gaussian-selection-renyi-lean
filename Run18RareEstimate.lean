import Run18RareSeparation
import Run18RareOpt
import Run18RareLevel

noncomputable section
open Real
namespace Selection

def rare18R (b : ℝ) := rare18A*rare18C b rare18D (rare18U b)
def rare18E (b : ℝ) := |rare18R b-1| + rare18R b*(rare18Error b/2+b)+8*rare18A*√b

variable {b : ℝ}

theorem rare18_gap_bound {u : ℝ} (hu : 0 ≤ u)
    (hh : √u+√rare18D-8*√b ≤ rare18C b rare18D (rare18U b) *
      (floor18A (rare18D+u) + rare18Error b/2+b)) :
    rare18Gap (√u) ≤ rare18E b := by
  have ha := floor18_a_pos (add_pos_of_pos_of_nonneg rare18_d.1 hu)
  have ht := floor18_a_one (rare18D+u)
  have he : (rare18R b-1)*floor18A (rare18D+u) ≤ |rare18R b-1| := by
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) ha.le).trans
      (mul_le_of_le_one_right (abs_nonneg _) ht.le)
  rw [show √rare18D = rare18A from sqrt_sq rare18_a.1.le] at hh
  rw [rare18Gap,sq_sqrt hu,rare18E]
  unfold rare18R at he ⊢
  linarith only [he,mul_le_mul_of_nonneg_left hh rare18_a.1.le]

theorem rare18_estimate {p : Fin (rare18N b) → ℝ} (s : Rare18Level b (rare18H b))
    (hD : rare18T b (rare18H b) = rare18D)
    (hu : rare18D+rare18Error b ≤ rare18U b)
    (hp : Orbit11Opt false (1+b) (rare18H b) p) :
    0 ≤ floor18S p b ∧ floor18S p b ≤ dagger18Z ∧
    rare18Gap (√(floor18S p b)) ≤ rare18E b := by
  have hb := s.order.1
  obtain ⟨hr,hn⟩ := rare18_support s hp
  have hl : 0 ≤ floor18S p b :=
    mul_nonneg (by positivity) (log_nonneg (by exact_mod_cast
      (show 1 ≤ (positiveSupport p).card-1 by omega)))
  have hm : floor18S p b ≤ rare18U b :=
    mul_le_mul_of_nonneg_left
      (log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (Nat.sub_le_sub_right hn 1)))
      (by positivity)
  exact ⟨hl,hm.trans (rare18_mesh hb).2.2.2,
    rare18_gap_bound hl (rare18_opt s hp hD rare18_d.1 hu)⟩

end Selection
