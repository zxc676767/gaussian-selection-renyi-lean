import Run18BandTestHead

/-! The input log odds interval from the entropy alone. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p v : Fin n → ℝ} {i j k : Fin n} {a h x u T η : ℝ}

def bandtest18K (h : ℝ) := log (1/(exp h-1))
def bandtest18U (n : ℕ) (a h : ℝ) := log ((↑(n-1 : ℕ):ℝ)/(1-exp ((1-a)*h/a)))

theorem bandtest18_pos (hh : h ∈ Ioo 0 (log 2)) : 0 < bandtest18K h := by
  have hh' : exp h < 2 := (exp_lt_exp.mpr hh.2).trans_eq (exp_log (by norm_num))
  exact log_pos ((one_lt_div (sub_pos.mpr (one_lt_exp_iff.mpr hh.1))).mpr (by linarith))

theorem bandtest18_deficit (ha : 1 < a) (hh : 0 < h) : 0 < 1-exp ((1-a)*h/a) :=
  sub_pos.mpr (exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (sub_neg.mpr ha) hh) (zero_lt_one.trans ha)))

theorem bandtest18_kl {b d : ℝ} (hh : 0 < h) (hb : 0 < b) (hd : exp (-h) ≤ d)
    (hs : b ≤ 1-d) : bandtest18K h ≤ log (d/b) := by
  have he := sub_pos.mpr (one_lt_exp_iff.mpr hh)
  have hl : 1 ≤ d*exp h := (div_le_iff₀ (exp_pos h)).mp
    (by rw [one_div,← exp_neg]; exact hd)
  exact log_le_log (one_div_pos.mpr he)
    ((div_le_div_iff₀ he hb).mpr (by linarith only [hs,hl]))

theorem bandtest18_ku {b d : ℝ} (ha : 1 < a) (hh : 0 < h) (hb : 0 < b)
    (hd : 0 < d) (hu : d ≤ exp ((1-a)*h/a))
    (hs : 1-d ≤ (↑(n-1 : ℕ):ℝ)*b) : log (d/b) ≤ bandtest18U n a h := by
  have ht := bandtest18_deficit ha hh
  apply log_le_log (div_pos hd hb)
  rw [div_le_div_iff₀ hb ht]
  have hz : d ≤ 1 := by linarith only [ht,hu]
  exact (mul_le_of_le_one_left ht.le hz).trans (by linarith only [hu,hs])

end Selection
