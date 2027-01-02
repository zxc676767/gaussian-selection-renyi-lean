import Run18ShiftPairBase

/-! The two trial profiles for the upper limiting problem.
The multiplicity c of the lower entry may be any real c ≥ 1. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {c t u x y m : ℝ}

def splitgain18M (c t : ℝ) := t+c*(1/t)
def splitgain18A (c t : ℝ) := splitgain18M c t/(c+1)
def splitgain18D (c t : ℝ) :=
  shiftpair18F t+c*shiftpair18F (1/t)-(c+1)*shiftpair18F (splitgain18A c t)

theorem splitgain18_one (hc : 1 ≤ c) : splitgain18D c 1 = 0 := by
  have he : splitgain18A c 1 = 1 := by
    rw [splitgain18A,splitgain18M,div_one,mul_one,add_comm 1,div_self (by linarith)]
  rw [splitgain18D,he,div_one]
  ring

theorem splitgain18_interval (hc : 1 ≤ c) (ht : 1 < t) :
    1/t < splitgain18A c t ∧ splitgain18A c t < t := by
  have hp : 0 < c := zero_lt_one.trans_le hc
  have hq := (one_div_lt_one_div_of_lt zero_lt_one ht).trans_le (le_of_eq (div_one 1))
  have hu := hq.trans ht
  rw [splitgain18A,splitgain18M,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor
  · linarith only [hu]
  linarith only [mul_lt_mul_of_pos_left hu hp]

theorem splitgain18_factor (hc : 1 ≤ c) (ht : 1 < t) :
    0 < log t^2-log (splitgain18A c t)^2 := by
  have hp := zero_lt_one.trans ht
  obtain ⟨hl,hu⟩ := splitgain18_interval hc ht
  have hh := one_div_pos.mpr hp
  have h1 := log_lt_log hh hl
  have h2 := log_lt_log (hh.trans hl) hu
  rw [one_div,log_inv] at h1
  rw [sq_sub_sq]
  exact mul_pos (by linarith only [h1]) (by linarith only [h2])

end Selection
