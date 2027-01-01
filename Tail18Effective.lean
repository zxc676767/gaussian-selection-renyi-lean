import Tail18Bound
import Tail18Shape

/-! A nonempty explicit interval in every entropy band. -/
noncomputable section
open Real Set
namespace Selection

variable {n j : ℕ} {p : Fin n → ℝ} {a h : ℝ}

theorem tail18_effective (ha : 1 < a) (hj : 0 < j) (hn : j < n)
    (hs : (a-1)*n ≤ 1/2000) :
    tail18Level j (n-j) a (exp (-tail18D n (a-1))) <
      log j + 1687500*(a-1)^2 ∧
    log j + 1687500*(a-1)^2 < log ((j:ℝ)+1) := by
  have hb := sub_pos.mpr ha
  have hn' : 1 < n := by omega
  have hl : 0 < n-j := by omega
  have he : j+(n-j) = n := by omega
  obtain ⟨_,heq,hd⟩ := tail18_scale hn' hb hs
  have hm := tail18_bound hj hl ha (exp_pos (-tail18D n (a-1)))
    (by rw [← Nat.cast_add,he];exact hd)
  have hs' := mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (show j+1 ≤ n from hn) : ((j+1:ℕ):ℝ) ≤ n) hb.le
  have hi := dense_nonempty (show 1 < j+1 by omega) ha (hs'.trans hs)
  rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at hi
  refine ⟨hm.trans_le ?_,hi⟩
  have hbn : a-1 ≤ 1/2000 := by
    have hh : 1 < (n:ℝ) := by exact_mod_cast hn'
    linarith only [hs,mul_lt_mul_of_pos_left hh hb]
  have ht := dense_log_estimate hb hbn
  rw [show 1+(a-1) = a by ring,← heq] at ht
  have hle := mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.sub_le n j) : ((n-j:ℕ):ℝ) ≤ n) (exp_pos (-tail18D n (a-1))).le
  have hlog := log_le_log (sub_pos.mpr hd) (sub_le_sub_left hle 1)
  have hmul := mul_le_mul_of_nonneg_left hlog
    (div_pos (zero_lt_one.trans ha) hb).le
  rw [neg_div,neg_mul] at ht
  linarith only [ht,hmul]

variable [NeZero n]

theorem tail18_maximum (ha : 1 < a) (hj : 0 < j) (hn : j+1 < n)
    (hs : (a-1)*n ≤ 1/2000)
    (hh : log j + 1687500*(a-1)^2 ≤ h) (hu : h ≤ log ((j:ℝ)+1))
    (ho : Orbit11Opt true a h p) :
    ∃ x y z, Orbit11Levels p j 1 (n-j-1) x y z ∧
      z < exp (-(1/(25*(a-1)))) / n ∧ exp (-(1/(25*(a-1)))) / n ≤ y := by
  have hn' : 1 < n := by omega
  obtain ⟨hc,he,hd⟩ := tail18_scale hn' (sub_pos.mpr ha) hs
  have he' : exp (-(1/(25*(a-1)))) / n = exp (-tail18D n (a-1)) := by
    rw [div_eq_iff (Nat.cast_pos.mpr (show 0 < n by omega) : (0:ℝ) < n).ne',mul_comm _ (n:ℝ),he]
  rw [he']
  exact tail18_shape ha hj hn hc hd
    (((tail18_effective ha hj (by omega : j < n) hs).1.trans_le hh).le) hu ho

end Selection

