import Run18RungBase

/-! Solve the threshold inequality by a single square root. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {d j k r s : ℕ} {x m : ℝ}

def rung18X (m : ℝ) := (√(1+4*(m/exp 1)^2)-1)/2
def rung18Index (d : ℕ) (m : ℝ) := min d ⌈rung18X m⌉₊

theorem rung18_pos (hm : 0 < m) : 0 < rung18X m := by
  have hh : 1 < 1+4*(m/exp 1)^2 := lt_add_of_pos_right _ (by positivity)
  have ht := sqrt_lt_sqrt zero_le_one hh
  rw [sqrt_one] at ht
  exact div_pos (sub_pos.mpr ht) (by norm_num)

theorem rung18_test (hm : 0 < m) (r : ℕ) :
    m ≤ rung18Next r ↔ rung18X m ≤ r := by
  rw [rung18Next,rung18Cut,Nat.cast_add,Nat.cast_one,← div_le_iff₀' (exp_pos _),
    le_sqrt (by positivity) (by positivity),rung18X,div_le_iff₀ (by norm_num : (0:ℝ) < 2),
    sub_le_iff_le_add,sqrt_le_iff]
  constructor
  · intro h
    exact ⟨by positivity,by linarith only [h]⟩
  intro h
  linarith only [h.2]

end Selection
