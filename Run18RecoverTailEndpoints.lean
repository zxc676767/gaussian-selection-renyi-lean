import Run18RecoverTailBase

/-! At zero mass the entropy is zero. At one half the entropy is
at least log two, for every conditional tail law. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {q : Fin n → ℝ} {a h x y w m : ℝ}

theorem recovertail18_continuous (q : Fin n → ℝ) :
    Continuous (recovertail18P q) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero =>
    simp only [recovertail18_zero]
    exact continuous_const.sub continuous_id
  | succ k =>
    simp only [recovertail18_succ]
    exact continuous_id.mul continuous_const

theorem recovertail18_start (q : Fin n → ℝ) (ha : 1 < a) :
    entropy a (recovertail18P q 0) = 0 := by
  rw [entropy,Fin.sum_univ_succ]
  simp [recovertail18_zero,recovertail18_succ,zero_rpow (zero_lt_one.trans ha).ne']

theorem recovertail18_end (hq : Law q) (ha : 1 < a) :
    log 2 ≤ entropy a (recovertail18P q (1/2)) := by
  have hx : (1/2:ℝ) ∈ Icc 0 (1/2) := ⟨by norm_num,le_rfl⟩
  have hl := recovertail18_leader hq hx
  have he := (bandtest18_max (recovertail18_law hq hx) ha rfl
    (i := 0) (by rw [recovertail18_zero]; norm_num) hl).1
  rw [recovertail18_zero,show (1:ℝ)-1/2 = 1/2 by norm_num] at he
  have hh := log_le_log (exp_pos _) he
  rw [log_exp,one_div,log_inv] at hh
  rw [one_div]
  exact neg_le_neg_iff.mp hh

end Selection
