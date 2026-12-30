import ZoneLift
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-! A conjugate-sign pair of algebraic roots for the lifted recurrence,
together with the exact norm identities. -/
noncomputable section
open Polynomial
namespace Selection

theorem cert8_pair (z : ℂ) : ∃ A B : ℂ,
    A+B = 2*(z-1) ∧ A*B = (1+z)^2 ∧ ‖A‖+‖B‖ = 2*(1+‖z‖) := by
  let w := z ^ ((↑(2:ℕ):ℂ)⁻¹)
  have hw : w^2 = z := Complex.cpow_nat_inv_pow z (by decide : 2 ≠ 0)
  refine ⟨(w+Complex.I)^2,(w-Complex.I)^2,?_,?_,?_⟩
  · rw [show (w+Complex.I)^2+(w-Complex.I)^2 = 2*(w^2+Complex.I^2) by ring,
      hw,Complex.I_sq,sub_eq_add_neg]
  · rw [← mul_pow,show (w+Complex.I)*(w-Complex.I) = w^2-Complex.I^2 by ring,
      hw,Complex.I_sq]
    ring
  rw [norm_pow,norm_pow,← hw,norm_pow,← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.I_re,Complex.I_im]
  ring

theorem cert8_pair_eval {z A B : ℂ} (hs : A+B = 2*(z-1)) (hp : A*B = (1+z)^2)
    (n : ℕ) : 2*(zoneV n).eval₂ Complex.ofRealHom z = A^n+B^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [zoneV];ring
  | one => simp [zoneV,hs]
  | more i hi hj =>
    rw [zoneV]
    simp only [eval₂_sub,eval₂_mul,eval₂_C,eval₂_add,eval₂_pow,eval₂_X,eval₂_one,
      ← hp]
    rw [map_ofNat]
    calc
      _ = (2*(z-1)) * (2*(zoneV (i+1)).eval₂ Complex.ofRealHom z) -
          A*B*(2*(zoneV i).eval₂ Complex.ofRealHom z) := by ring
      _ = _ := by rw [← hs,hj,hi];ring

end Selection
