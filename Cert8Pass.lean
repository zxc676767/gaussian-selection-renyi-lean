import Cert8Batches0
import Cert8Batches1
import Cert8Anchor
import Mathlib.Tactic.IntervalCases

/-! Every one of the 1472 test results, with the initial rational anchor. -/
namespace Selection

theorem cert8_batch_all (k : ℕ) (hk : k < 46) :
    cert8Batch cert8Atlas (32*k) 32 = true := by
  interval_cases k
  · exact cert8_batch_00
  · exact cert8_batch_01
  · exact cert8_batch_02
  · exact cert8_batch_03
  · exact cert8_batch_04
  · exact cert8_batch_05
  · exact cert8_batch_06
  · exact cert8_batch_07
  · exact cert8_batch_08
  · exact cert8_batch_09
  · exact cert8_batch_10
  · exact cert8_batch_11
  · exact cert8_batch_12
  · exact cert8_batch_13
  · exact cert8_batch_14
  · exact cert8_batch_15
  · exact cert8_batch_16
  · exact cert8_batch_17
  · exact cert8_batch_18
  · exact cert8_batch_19
  · exact cert8_batch_20
  · exact cert8_batch_21
  · exact cert8_batch_22
  · exact cert8_batch_23
  · exact cert8_batch_24
  · exact cert8_batch_25
  · exact cert8_batch_26
  · exact cert8_batch_27
  · exact cert8_batch_28
  · exact cert8_batch_29
  · exact cert8_batch_30
  · exact cert8_batch_31
  · exact cert8_batch_32
  · exact cert8_batch_33
  · exact cert8_batch_34
  · exact cert8_batch_35
  · exact cert8_batch_36
  · exact cert8_batch_37
  · exact cert8_batch_38
  · exact cert8_batch_39
  · exact cert8_batch_40
  · exact cert8_batch_41
  · exact cert8_batch_42
  · exact cert8_batch_43
  · exact cert8_batch_44
  · exact cert8_batch_45

theorem cert8_batch_entry {f : ℕ → ℕ} {j n : ℕ} (h : cert8Batch f j n = true)
    {m : ℕ} (hm : m < n) :
    cert8Verify ((↑(j+m:ℕ):ℤ)-736) (f (j+m)) (f (j+m+1)) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [cert8Batch,Bool.and_eq_true] at h
    rcases (Nat.lt_succ_iff.mp hm).eq_or_lt with rfl|hh
    · rw [Nat.cast_add];exact h.2
    exact ih h.1 hh

theorem cert8_verify {j : ℕ} (hj : j < 1472) :
    cert8Verify ((j:ℤ)-736) (cert8Atlas j) (cert8Atlas (j+1)) = true := by
  have h := cert8_batch_entry (cert8_batch_all (j/32) (by omega))
    (Nat.mod_lt j (by decide : 0 < 32))
  rwa [Nat.div_add_mod] at h

set_option exponentiation.threshold 2048 in
theorem cert8_origin : cert8Head (cert8Atlas 0) = (cert8Start:ℤ) := by decide +kernel

end Selection
