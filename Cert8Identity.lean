import Cert8Lifted
import Cert8Form
import Mathlib.Algebra.Polynomial.Roots

/-! Coefficientwise margin for the rational surrogate in the original
degree-8192 Bernstein test. -/
noncomputable section
open Polynomial Real Finset
namespace Selection

def cert8LongFit (i : Fin 31) (k : ℕ) : ℝ :=
  cert8At (cert8Long i.val) k / 10^40 + if k = 0 then 5/10^18 else 0

theorem cert8_long_eq (i : Fin 31) (t : ℝ) :
    zoneCosFit 384 (cert8LongFit i) t =
      zoneCosFit 384 (cert8At (cert8Long i.val)) t / 10^40 + 5/10^18 := by
  simp only [zoneCosFit,cert8LongFit,add_mul,sum_add_distrib,ite_mul,zero_mul,sum_div,
    div_mul_eq_mul_div]
  simp

theorem cert8_identity_eval {M : ℕ} (hm : 111 ≤ M) (xs : List ℤ) (hl : xs.length = 112)
    {u t : ℝ} (hu : 0 < 1+u) (ht : u-1 = (1+u)*cos t) :
    (cert8Polynomial M xs).eval₂ (Int.castRingHom ℝ) u =
      (1+u)^M * zoneCosFit 384 (cert8At xs) t := by
  have hK : (cert8Lin 1 1).eval₂ (Int.castRingHom ℝ) u = 1+u := by simp [cert8Lin]
  have hT : (cert8Lin (-1) 1).eval₂ (Int.castRingHom ℝ) u = (1+u)*cos t := by
    simp only [cert8Lin,eval₂_add,eval₂_mul,eval₂_C,eval₂_X,Int.coe_castRingHom]
    push_cast
    rw [← ht]
    ring
  obtain ⟨he,_,_⟩ := cert8_expand _ _ _ _ _ hK hT xs
  rw [hl] at he
  have hx := cert8_fit xs t (by omega)
  rw [hl] at hx
  rw [cert8Polynomial,eval₂_mul,eval₂_pow,hK,hx]
  apply mul_left_cancel₀ hu.ne'
  rw [← mul_assoc,he,mul_right_comm,← pow_add,
    show 112+(M-111) = M+1 by omega,pow_succ',mul_assoc]

theorem cert8_identity {M : ℕ} (hm : 384 ≤ M+1) (i : Fin 31) :
    zoneLift M 384 (cert8LongFit i) =
    C (1/10^40)*(cert8Polynomial M (cert8Long i.val)).map (Int.castRingHom ℝ) +
    C (5/10^18)*(1+X)^M := by
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono
  intro u hu'
  have hu : 0 ≤ u := by obtain ⟨n,rfl⟩ := hu'; exact Nat.cast_nonneg n
  have hp : 0 < 1+u := by linarith
  let t := arccos ((u-1)/(1+u))
  have ht : u-1 = (1+u)*cos t := by
    unfold t
    rw [cos_arccos ((le_div_iff₀ hp).mpr (by linarith)) ((div_le_iff₀ hp).mpr (by linarith)),
      mul_div_cancel₀ _ hp.ne']
  change eval u _ = eval u _
  rw [zoneLift_eval ht hm,cert8_long_eq,eval_add,eval_mul,eval_C,eval_map,
    cert8_identity_eval (by omega) _ (cert8_wide i).1 hp ht,
    eval_mul,eval_C,eval_pow,eval_add,eval_one,eval_X]
  ring

theorem cert8_margin (i : Fin 31) (k : ℕ) :
    (5:ℝ)/10^18*(8192:ℕ).choose k ≤ (zoneLift 8192 384 (cert8LongFit i)).coeff k := by
  rw [cert8_identity (by decide),coeff_add,coeff_C_mul,coeff_C_mul,coeff_map,coeff_one_add_X_pow]
  apply le_add_of_nonneg_left
  exact mul_nonneg (by norm_num) (Int.cast_nonneg.mpr (cert8_raised i k))

end Selection
