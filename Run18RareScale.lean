import Run18RarePower

noncomputable section
open Real Set
namespace Selection

variable {b h d : ℝ} {m : ℕ}

theorem rare18_sqrt {b : ℝ} (hb : 0 < b) (d : ℝ) :
    √(rare18T b d) = √b*rare18L d := by
  rw [rare18T,show -2*b*log d = b*(-2*log d) by ring,sqrt_mul hb.le]
  rfl

theorem rare18_le (hb : 0 < b)
    (he : rare18T b d ≤ floor18U m b) :
    rare18L d ≤ barrier18K m := by
  apply le_of_mul_le_mul_left _ (sqrt_pos.mpr hb)
  simpa only [rare18_sqrt hb,floor18U,show 2*b*log (m:ℝ) = b*(2*log m) by ring,
    sqrt_mul hb.le,barrier18K] using sqrt_le_sqrt he

theorem rare18_shift (hb : 0 < b) (hd : d ∈ Ioo (0:ℝ) 1) (m : ℕ) :
    √b*(barrier18K m + rare18L d + 2/rare18L d) =
      √(floor18U m b) + √(rare18T b d) + 2*b/√(rare18T b d) := by
  have hs := sqrt_pos.mpr hb
  have hl := (rare18_scale hd).1
  rw [floor18U,show 2*b*log (m:ℝ) = b*(2*log m) by ring,sqrt_mul hb.le,
    rare18_sqrt hb,barrier18K]
  rw [mul_add,mul_add]
  congr 1
  field_simp
  linarith only [congrArg (fun y => y*rare18L d) (sq_sqrt hb.le)]

end Selection
