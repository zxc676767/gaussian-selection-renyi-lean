import Cert8Signed
import Cert8Local
import Cert8Lift

/-! The offset polynomial converts a signed coefficient bound into
two unsigned radix tests. -/
noncomputable section
open Polynomial
namespace Selection
set_option exponentiation.threshold 2048
set_option maxRecDepth 4000

def cert8Window : ℕ → ℤ[X]
  | 0 => 0
  | n+1 => 1+X*cert8Window n

theorem cert8_window_bound (n : ℕ) : cert8Bound (cert8Window n) 1 := by
  induction n with
  | zero => intro i;simp [cert8Window]
  | succ n ih =>
    intro i
    rw [cert8Window,coeff_add,coeff_one]
    cases i with
    | zero => simp
    | succ i => simpa [coeff_X_mul] using ih i

theorem cert8_window_real (n : ℕ) {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ 1) :
    0 ≤ (cert8Window n).eval₂ (Int.castRingHom ℝ) t ∧
    (cert8Window n).eval₂ (Int.castRingHom ℝ) t ≤ n := by
  induction n with
  | zero => simp [cert8Window]
  | succ n ih =>
    rw [cert8Window,eval₂_add,eval₂_one,eval₂_mul,eval₂_X,Nat.cast_succ]
    exact ⟨add_nonneg zero_le_one (mul_nonneg hl ih.1),
      by linarith only [(mul_le_of_le_one_left ih.1 hu).trans ih.2]⟩

theorem cert8_window_eval (B n : ℕ) :
    (cert8Window n).eval (B:ℤ) = cert8Geo B n := by
  induction n with
  | zero => simp [cert8Window,cert8Geo]
  | succ n ih => simp [cert8Window,cert8Geo,ih]

theorem cert8_window_div {B : ℕ} (h : 1 < B) (n : ℕ) :
    (B^n-1)/(B-1) = cert8Geo B n := by
  obtain _|b := B
  · omega
  have hb : 0 < b := by omega
  rw [cert8_geo,Nat.add_sub_cancel_left,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ hb]

def cert8Barrier := C (cert8Limit:ℤ)*cert8Window 77

theorem cert8_barrier_bound : cert8Bound cert8Barrier cert8Limit := by
  have h := (cert8_window_bound 77).mul (show |(cert8Limit:ℤ)| ≤ cert8Limit by
    rw [abs_of_nonneg (Int.ofNat_nonneg _)])
  simpa [cert8Barrier] using h

theorem cert8_barrier_eval :
    cert8Barrier.eval (cert8Base:ℤ) = cert8Offset := by
  rw [cert8Barrier,eval_mul,eval_C,cert8_window_eval,cert8Offset,
    cert8_window_div (by decide +kernel : 1 < cert8Base),Nat.cast_mul]

theorem cert8_bulk_nonneg (P : ℤ[X]) (h : cert8BulkInt (P.eval (cert8Base:ℤ)) = true)
    (hb : ∀ j, |P.coeff j| < 2^1023) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ P.eval₂ (Int.castRingHom ℝ) t := by
  simp only [cert8BulkInt,Bool.and_eq_true,decide_eq_true_eq] at h
  have hs := cert8_wide_signs (P := P) (w := 1023) (n := 77) h.1 h.2 hb
  rw [eval₂_eq_sum]
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (show (0:ℝ) ≤ (Int.castRingHom ℝ) _ from Int.cast_nonneg.mpr
    (hs i)) (pow_nonneg ht i)

end Selection
