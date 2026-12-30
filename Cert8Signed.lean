import Cert8Mask
import Cert8Digits

/-! The packed check is valid for signed polynomials, with a variable
bit width and no requirement that the polynomial have exact degree. -/
noncomputable section
open Polynomial
namespace Selection

theorem cert8_peel {w n x : ℕ} (h : cert8Bulk (2^(w+1)) n x = true) :
    x % 2^(w+1) < 2^w ∧ cert8Bulk (2^(w+1)) (n-1) (x / 2^(w+1)) = true := by
  cases n with
  | zero =>
    simp only [cert8Bulk,Bool.and_eq_true,decide_eq_true_eq,pow_zero] at h
    have hx : x = 0 := by omega
    subst x
    simp [cert8Bulk,Nat.pow_pos]
  | succ n => exact cert8_unpack h

theorem cert8_wide_digit {x y a : ℤ} {w : ℕ}
    (hn : 0 ≤ x) (he : x = y*(↑(2^(w+1):ℕ):ℤ)+a)
    (ha : |a| < 2^w) (hm : x.toNat % 2^(w+1) < 2^w) :
    0 ≤ a ∧ 0 ≤ y ∧ x.toNat / 2^(w+1) = y.toNat := by
  let d : ℤ := ↑(x.toNat / 2^(w+1))
  let r : ℤ := ↑(x.toNat % 2^(w+1))
  have hr : r < 2^w := by unfold r;exact_mod_cast hm
  have hr' : 0 ≤ r := Int.ofNat_nonneg _
  have hd : 0 ≤ d := Int.ofNat_nonneg _
  have e : (↑(2^(w+1):ℕ):ℤ)*d + r = x := by
    rw [← Int.toNat_of_nonneg hn]
    simp only [d,r,Int.toNat_natCast]
    exact_mod_cast Nat.div_add_mod x.toNat (2^(w+1))
  push_cast at he e
  rw [pow_succ] at he e
  have ha' := abs_lt.mp ha
  have hp : (0:ℤ) ≤ 2^w := pow_nonneg (by norm_num) _
  have hy : y = d := by
    rcases lt_trichotomy y d with h|h|h
    · exfalso
      have h1 : y+1 ≤ d := by omega
      linarith only [mul_le_mul_of_nonneg_left h1 hp,ha'.2,he,e,hr',hp]
    · exact h
    exfalso
    have h1 : d+1 ≤ y := by omega
    linarith only [mul_le_mul_of_nonneg_left h1 hp,ha'.1,he,e,hr]
  rw [hy] at he ⊢
  exact ⟨by linarith only [he,e,hr'],hd,by simp only [d,Int.toNat_natCast]⟩

theorem cert8_wide_signs {w n : ℕ} {P : ℤ[X]} (h : 0 ≤ P.eval (↑(2^(w+1):ℕ):ℤ))
    (hp : cert8Bulk (2^(w+1)) n (P.eval (↑(2^(w+1):ℕ):ℤ)).toNat = true)
    (hb : ∀ j, |P.coeff j| < 2^w) (i : ℕ) : 0 ≤ P.coeff i := by
  induction i generalizing n P with
  | zero =>
    have e := congrArg (eval (↑(2^(w+1):ℕ):ℤ)) (divX_mul_X_add P).symm
    rw [eval_add,eval_mul,eval_X,eval_C] at e
    exact (cert8_wide_digit h e (hb 0) (cert8_peel hp).1).1
  | succ i ih =>
    have e := congrArg (eval (↑(2^(w+1):ℕ):ℤ)) (divX_mul_X_add P).symm
    rw [eval_add,eval_mul,eval_X,eval_C] at e
    obtain ⟨hm,hp'⟩ := cert8_peel hp
    obtain ⟨_,hy,hdiv⟩ := cert8_wide_digit h e (hb 0) hm
    rw [hdiv] at hp'
    rw [← coeff_divX]
    exact ih hy hp' (fun j => by rw [coeff_divX]; exact hb _)

end Selection
