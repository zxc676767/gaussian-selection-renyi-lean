import Cert8Lift
import ZoneLift

/-! The polynomial packed by the checker represents the same
trigonometric series on all three rational pieces. -/
noncomputable section
open Polynomial Real Finset
namespace Selection

def cert8At (xs : List ℤ) (i : ℕ) : ℝ :=
  ((xs.reverse[i]?.getD 0 : ℤ) : ℝ)

theorem cert8_append (xs : List ℤ) (x : ℤ) (t : ℝ) :
    zoneCosFit (x::xs).length (cert8At (x::xs)) t =
    zoneCosFit xs.length (cert8At xs) t + x * cos ((xs.length:ℝ)*t) := by
  rw [List.length_cons,zoneCosFit,sum_range_succ,zoneCosFit]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    simp only [cert8At,List.reverse_cons,List.getElem?_append_left
      (show i < xs.reverse.length by simpa using mem_range.mp hi)]
  rw [cert8At,List.reverse_cons,List.getElem?_append_right
    (show xs.reverse.length ≤ xs.length by simp)]
  simp

theorem cert8_expand (K T : ℤ[X]) (r z t : ℝ)
    (hK : K.eval₂ (Int.castRingHom ℝ) z = r)
    (hT : T.eval₂ (Int.castRingHom ℝ) z = r*cos t) (xs : List ℤ) :
    let p := cert8Lift K T xs
    let n := xs.length
    let e := eval₂ (Int.castRingHom ℝ) z
    r*e p.1 = r^n * zoneCosFit n (cert8At xs) t ∧
      e p.2.1 = r^n * cos ((n:ℝ)*t) ∧
      e p.2.2 = r^(n+1) * cos (((n+1:ℕ):ℝ)*t) := by
  induction xs with
  | nil => simp [cert8Lift,zoneCosFit,hT]
  | cons x xs ih =>
    obtain ⟨h1,h2,h3⟩ := ih
    have h4 := cert8_append xs x t
    rw [List.length_cons] at h4
    simp only [cert8Lift,eval₂_add,eval₂_mul,eval₂_C,eval₂_pow,eval₂_sub,
      hK,hT,Int.coe_castRingHom,h2,h3,h4,List.length_cons]
    refine ⟨?_,trivial,?_⟩
    · rw [pow_succ,mul_add,h1]
      ring
    rw [zone_cos_step]
    push_cast
    ring

theorem cert8_fit (xs : List ℤ) (t : ℝ) (h : xs.length ≤ 384) :
    zoneCosFit 384 (cert8At xs) t = zoneCosFit xs.length (cert8At xs) t := by
  unfold zoneCosFit
  symm
  apply sum_subset (range_mono h)
  intro i _ hi
  have hle := le_of_not_gt (mt mem_range.mpr hi)
  simp [cert8At,List.getElem?_eq_none (show xs.reverse.length ≤ i by simpa using hle)]

end Selection
