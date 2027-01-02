import LongRatio
import Mathlib.Data.Real.Pi.Bounds

/-! The coefficient in the simultaneous test. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n m l : ℕ} {p v : Fin n → ℝ} {i j : Fin n} {K E k u a h x : ℝ}

def regime18J (K : ℝ) := √(2*π)*(1+2*√K)
def regime18E (n : ℕ) (K : ℝ) := n*log (regime18J K)/K

theorem regime18_base (hK : 10 ≤ K) : 1 ≤ log (regime18J K) := by
  have hs : 1 ≤ √K :=
    (le_sqrt (by norm_num) (by linarith)).mpr (by linarith only [hK])
  have ht : 1 ≤ √(2*π) :=
    (le_sqrt (by norm_num) (by positivity)).mpr (by linarith [pi_gt_three])
  have hp : exp 1 ≤ regime18J K :=
    (show exp 1 ≤ 1+2*√K by linarith only [exp_one_lt_d9,hs]).trans
      (le_mul_of_one_le_left (by positivity) ht)
  simpa only [log_exp] using log_le_log (exp_pos _) hp

theorem regime18_level (hK : 10 ≤ K) (hk : K ≤ k) (n : ℕ) :
    (n:ℝ) ≤ regime18E n K*k := by
  have hp : 0 < K := by linarith only [hK]
  have hu := regime18_base hK
  have he : 0 ≤ regime18E n K := div_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans hu)) hp.le
  apply le_trans _ (mul_le_mul_of_nonneg_left hk he)
  rw [regime18E,div_mul_cancel₀ _ hp.ne']
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) hu

theorem regime18_small (hn : 3 ≤ n) (hK : 10 ≤ K) (hE : regime18E n K ≤ 1/10) :
    0 < regime18E n K ∧ 10*(n:ℝ) ≤ K := by
  have hp : 0 < K := by linarith only [hK]
  have h0 : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hl := regime18_level hK (le_refl K) n
  exact ⟨pos_of_mul_pos_left (h0.trans_le hl) hp.le,
    by linarith only [hl,mul_le_mul_of_nonneg_right hE hp.le]⟩

end Selection
