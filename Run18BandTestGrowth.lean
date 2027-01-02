import Min12Kernel

/-! The transition function is used only at strictly positive arguments. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {a h x u T η : ℝ}

theorem bandtest18_growth : StrictMonoOn min12J (Ioi 0) := by
  have hd (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) := min12_J_deriv (ne_of_gt ht)
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
  intro t ht
  have hp : 0 < t := interior_subset ht
  rw [(hd t hp).deriv,min12J1]
  apply div_pos _ (sq_pos_of_pos hp)
  have hs := Real.add_one_lt_exp (neg_ne_zero.mpr hp.ne')
  rw [exp_neg,← one_div,lt_div_iff₀ (exp_pos _)] at hs
  linarith only [hs]

theorem bandtest18_exp {b d : ℝ} (hb : 0 < b) (hd : 0 < d) (ha : 0 < a)
    (hlt : d < a) :
    min12J (b*log (a/d)) * (b*d^b*log (a/d)) = a^b-d^b := by
  have hl := log_pos ((one_lt_div hd).mpr hlt)
  rw [min12J,mul_right_comm b (d^b) (log _),← mul_assoc,div_mul_cancel₀ _ (mul_pos hb hl).ne',
    mul_comm b,← rpow_def_of_pos (div_pos ha hd),div_rpow ha.le hd.le,sub_mul,
    div_mul_cancel₀ _ (rpow_pos_of_pos hd _).ne',one_mul]

end Selection
