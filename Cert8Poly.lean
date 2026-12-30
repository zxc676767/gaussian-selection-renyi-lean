import Cert8Jet
import MillsSigns

/-! Real evaluations of the local polynomials, including endpoint
interpolation, positivity and differentiation. -/
noncomputable section
open Polynomial
namespace Selection

def cert8Val (xs : List ℤ) (t : ℝ) : ℝ :=
  (cert8Power xs).eval₂ (Int.castRingHom ℝ) t

def cert8Slope (xs : List ℤ) (t : ℝ) : ℝ :=
  (cert8Prime xs).eval₂ (Int.castRingHom ℝ) t

theorem cert8_val_cons (x : ℤ) (xs : List ℤ) (t : ℝ) :
    cert8Val (x::xs) t = x+t*cert8Val xs t := by
  rw [cert8Val,cert8Power,eval₂_add,eval₂_C,eval₂_mul,eval₂_X,Int.coe_castRingHom,cert8Val]

theorem cert8_val_one (xs : List ℤ) : cert8Val xs 1 = xs.sum := by
  induction xs with
  | nil => simp [cert8Val,cert8Power]
  | cons x xs ih => simp [cert8_val_cons,ih]

theorem cert8_val_zero (p : ℕ) : cert8Val (cert8Local p) 0 = cert8Head p := by
  rw [cert8_head p,cert8_val_cons,zero_mul,add_zero]

theorem cert8_slope (xs : List ℤ) (t : ℝ) :
    HasDerivAt (cert8Val xs) (cert8Slope xs t) t := by
  induction xs with
  | nil =>
    rw [show cert8Val [] = fun _ => (0:ℝ) by funext u;simp [cert8Val,cert8Power]]
    simpa [cert8Slope,cert8Prime] using hasDerivAt_const t (0:ℝ)
  | cons x xs ih =>
    rw [show cert8Val (x::xs) = fun u => x+u*cert8Val xs u from funext (cert8_val_cons x xs)]
    simpa only [cert8Slope,cert8Prime,eval₂_add,eval₂_mul,eval₂_X,one_mul,cert8Val]
      using ((hasDerivAt_id' t).mul ih).const_add (x:ℝ)

theorem cert8_negative (xs : List ℤ) {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ 1) :
    (cert8Negative xs:ℝ) ≤ 0 ∧ (cert8Negative xs:ℝ) ≤ t*cert8Val xs t := by
  induction xs with
  | nil => simp [cert8Negative,cert8Val,cert8Power]
  | cons x xs ih =>
    rw [cert8Negative,cert8_val_cons,Int.cast_add,Int.cast_min,Int.cast_zero]
    have hh : min (x:ℝ) 0 + cert8Negative xs ≤ 0 :=
      add_nonpos (min_le_right ..) ih.1
    refine ⟨hh,?_⟩
    apply le_trans (b := t * (min (x:ℝ) 0 + cert8Negative xs))
    · simpa using mul_le_mul_of_nonpos_right hu hh
    exact mul_le_mul_of_nonneg_left (add_le_add (min_le_left ..) ih.2) hl

theorem cert8_val_pos {c : ℤ} {p q : ℕ} (h : cert8Verify c p q = true)
    {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ 1) : 0 ≤ cert8Val (cert8Local p) t := by
  simp only [cert8Verify,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [cert8_head p,cert8_val_cons]
  have hh : 0 ≤ (cert8Head p:ℝ)+cert8Negative (cert8Local p).tail :=
    by exact_mod_cast h.1.1.1
  exact hh.trans (add_le_add le_rfl (cert8_negative _ hl hu).2)

theorem cert8_val_join {c : ℤ} {p q : ℕ} (h : cert8Verify c p q = true) :
    cert8Val (cert8Local p) 1 = (cert8Head q:ℝ) := by
  simp only [cert8Verify,Bool.and_eq_true,beq_iff_eq] at h
  rw [cert8_val_one,h.1.1.2]

end Selection
