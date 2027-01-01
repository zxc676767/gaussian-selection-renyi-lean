import Run18RaceKernel

noncomputable section
open Real Set
namespace Selection

variable {m : ℕ} {d b : ℝ}

theorem race18_small_branch (hm : 0 < m) (hb : 0 < b) (hd : d ∈ Ioo (0:ℝ) 1)
    (hu : m*d ≤ 1) :
    let t := √(log (m:ℝ)-log d)
    0 < t ∧ rare18L d ≤ 2*t ∧
    race18W (rare18T b d) (floor18U m b) = √b*(2*t) := by
  have hp : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hl := log_nonneg hp
  have h := log_neg hd.1 hd.2
  have he := log_nonpos (mul_nonneg (Nat.cast_nonneg _) hd.1.le) hu
  rw [log_mul (Nat.cast_pos.mpr hm).ne' hd.1.ne'] at he
  have hv := sub_pos.mpr (h.trans_le hl)
  have hu' : floor18U m b ≤ rare18T b d := by
    unfold floor18U rare18T
    linarith only [mul_nonpos_of_nonneg_of_nonpos hb.le he]
  dsimp only
  refine ⟨sqrt_pos.mpr hv,?_,?_⟩
  · apply sqrt_le_iff.mpr
    rw [mul_pow,sq_sqrt hv.le]
    exact ⟨by positivity,by linarith only [hl,h]⟩
  rw [race18_left (race18_k hm hb).1 hu',
    show 2*(rare18T b d+floor18U m b) = b*(2^2*(log (m:ℝ)-log d)) by
      unfold rare18T floor18U;ring,
    sqrt_mul hb.le,sqrt_mul (sq_nonneg _),sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]

theorem race18_large_branch (hm : 0 < m) (hb : 0 < b) (hd : 0 < d)
    (hu : 1 ≤ m*d) :
    rare18L d ≤ barrier18K m ∧
    race18W (rare18T b d) (floor18U m b) = √b*(barrier18K m+rare18L d) := by
  have he := log_nonneg hu
  rw [log_mul (Nat.cast_pos.mpr hm).ne' hd.ne'] at he
  have hv : rare18T b d ≤ floor18U m b := by
    unfold floor18U rare18T
    linarith only [mul_nonneg hb.le he]
  refine ⟨rare18_le hb hv,?_⟩
  rw [race18_right hv,rare18_sqrt hb,(race18_k hm hb).2]
  ring

end Selection
