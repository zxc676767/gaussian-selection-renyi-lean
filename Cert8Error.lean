import Cert8Jet
import Cert8Window

/-! A signed differential residual is checked as one packed integer.
A priori norm bounds exclude every carry before the digit test. -/
noncomputable section
open Polynomial
namespace Selection
set_option exponentiation.threshold 2048

def cert8Error (c : ℤ) (xs : List ℤ) : ℤ[X] :=
  C (1024*cert8Scale:ℤ)*cert8Prime xs +
  C (cert8Scale:ℤ)*((C c+X)*cert8Power xs) +
  C 32*(cert8Power xs*cert8Power xs)

theorem cert8_error_eval (c : ℤ) (xs : List ℤ) :
    (cert8Error c xs).eval (cert8Base:ℤ) = cert8Residual c xs := by
  simp only [cert8Residual,cert8_jet,cert8Error,eval_add,eval_mul,eval_C,eval_X]
  ring

theorem cert8_error_bound (p : ℕ) {c : ℤ} (hc : |c| ≤ 736) :
    cert8Bound (cert8Error c (cert8Local p)) (10^280) := by
  have hl := cert8_list_size p
  have ha := cert8_list_abs p
  have hb := cert8_list_bound ha
  have hd := cert8_prime_bound (by norm_num) ha
  have hm := cert8_list_mul hb ha
  have he : cert8Bound ((C c+X)*cert8Power (cert8Local p))
      (736*((cert8Local p).length*10^130)+((cert8Local p).length*10^130:ℤ)) := by
    rw [add_mul]
    exact (hb.mul hc).add hb.shift le_rfl
  have h1 := hd.mul (show |(1024*cert8Scale:ℤ)| ≤ 1024*10^125 by norm_num [cert8Scale])
  have h2 := he.mul (show |(cert8Scale:ℤ)| ≤ 10^125 by norm_num [cert8Scale])
  have h3 := hm.mul (show |(32:ℤ)| ≤ 32 by norm_num)
  exact (h1.add h2 le_rfl).add h3 (by rw [hl];norm_num)

theorem cert8_error_test {c : ℤ} (hc : |c| ≤ 736) {p q : ℕ}
    (h : cert8Verify c p q = true) {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ 1) :
    |(cert8Error c (cert8Local p)).eval₂ (Int.castRingHom ℝ) t| ≤
      77*(cert8Limit:ℝ) := by
  let P := cert8Error c (cert8Local p)
  simp only [cert8Verify,Bool.and_eq_true] at h
  have h1 : cert8BulkInt ((cert8Barrier+P).eval (cert8Base:ℤ)) = true := by
    rw [eval_add,cert8_barrier_eval,cert8_error_eval]
    exact h.1.2
  have h2 : cert8BulkInt ((cert8Barrier-P).eval (cert8Base:ℤ)) = true := by
    rw [eval_sub,cert8_barrier_eval,cert8_error_eval]
    exact h.2
  have hd : (cert8Limit:ℤ)+10^280 < 2^1023 := by norm_num [cert8Limit]
  have hp := cert8_error_bound p hc
  have ha := cert8_bulk_nonneg _ h1
    (fun j => (cert8_barrier_bound.add hp le_rfl j).trans_lt hd) hl
  have hb := cert8_bulk_nonneg _ h2
    (fun j => (cert8_barrier_bound.sub hp le_rfl j).trans_lt hd) hl
  have hm : cert8Barrier.eval₂ (Int.castRingHom ℝ) t ≤ 77*(cert8Limit:ℝ) := by
    rw [cert8Barrier,eval₂_mul,eval₂_C,Int.coe_castRingHom,mul_comm]
    push_cast
    exact mul_le_mul_of_nonneg_right (by simpa using (cert8_window_real 77 hl hu).2)
      (Nat.cast_nonneg _)
  rw [eval₂_add] at ha
  rw [eval₂_sub] at hb
  change |P.eval₂ (Int.castRingHom ℝ) t| ≤ _
  rw [abs_le]
  constructor <;> linarith only [ha,hb,hm]

end Selection
