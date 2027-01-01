import Run18DropShape

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {b a c x y ε : ℝ} {n : ℕ} {p q : Fin n → ℝ}

def drop18Ratio (p q : Fin n → ℝ) :=
  ((positiveSupport p).card : ℝ) / ((positiveSupport q).card : ℝ)

theorem drop18_ratio (hp : Law p) (hq : Law q) (b : ℝ) :
    0 < drop18Ratio p q ∧ 2*b*log (drop18Ratio p q) =
      floor18U (positiveSupport p).card b - floor18U (positiveSupport q).card b := by
  have h := (Nat.cast_pos.mpr (support_pos hp) : 0 < ((positiveSupport p).card : ℝ))
  have k := (Nat.cast_pos.mpr (support_pos hq) : 0 < ((positiveSupport q).card : ℝ))
  exact ⟨div_pos h k,by rw [drop18Ratio,log_div h.ne' k.ne',mul_sub]; rfl⟩

theorem drop18_upper (hb : 0 < b) (ha : 0 < a) (hac : a < c)
    (hp : Law p) (hq : Law q)
    (he : law18Error p b a < ε) (hf : law18Error q b c < ε) :
    2*b*log (drop18Ratio p q) < drop18L (floor18U n b)+2*ε := by
  have ht : floor18T b a ≤ floor18T b c :=
    mul_le_mul_of_nonneg_left hac.le (by positivity)
  have hd : rare18T b c ≤ rare18T b a := mul_le_mul_of_nonpos_left
    (log_le_log ha hac.le) (by linarith only [hb] : -2*b ≤ 0)
  have hl : apex18Goal n b a - apex18Goal n b c ≤ drop18L (floor18U n b) :=
    drop18_leading ht (le_max_right _ _) (max_le_max hd le_rfl)
  rw [(drop18_ratio hp hq b).2]
  linarith only [hl,(abs_lt.mp he).2,(abs_lt.mp hf).1]

end Selection
