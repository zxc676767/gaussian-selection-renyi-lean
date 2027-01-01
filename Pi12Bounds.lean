import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

/-! A 90-place enclosure of π. Machin's identity is imported from mathlib.
We prove a uniform elementary remainder bound and replay the two finite sums
using integer arithmetic in the kernel. -/

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 512

def pi12Poly : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n+1, t => pi12Poly n t + (-1)^n*t^(2*n+1)/((2*n+1:ℕ):ℝ)

theorem pi12_poly_zero (n : ℕ) : pi12Poly n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pi12Poly,ih]

theorem pi12_poly_deriv (n : ℕ) (t : ℝ) :
    HasDerivAt (pi12Poly n) ((1-(-(t^2))^n)/(1+t^2)) t := by
  induction n with
  | zero => simpa [pi12Poly] using hasDerivAt_const t (0:ℝ)
  | succ n ih =>
    have hd := (((hasDerivAt_id' t).pow (2*n+1)).const_mul ((-1:ℝ)^n)).div_const
      ((2*n+1:ℕ):ℝ)
    convert ih.add hd using 1
    have h0 : 0 < 1+t^2 := by positivity
    have h1 : 0 < ((2*n+1:ℕ):ℝ) := by positivity
    have he : (-(t^2))^n = (-1)^n*t^(2*n) := by
      rw [pow_mul,← mul_pow,neg_one_mul]
    rw [pow_succ (-(t^2)),he,Nat.add_sub_cancel]
    field_simp
    ring

theorem pi12_error (n : ℕ) {x : ℝ} (hx : 0 < x) :
    |arctan x-pi12Poly n x| ≤ x^(2*n+1) := by
  let F := fun t => arctan t-pi12Poly n t
  let D := fun t : ℝ => (-(t^2))^n/(1+t^2)
  have hd (t) : HasDerivAt F (D t) t := by
    convert (hasDerivAt_arctan t).sub (pi12_poly_deriv n t) using 1
    unfold D
    ring
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope F D hx
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  have hl : |D z| ≤ (x^2)^n := by
    rw [show D z = (-(z^2))^n/(1+z^2) by rfl,abs_div,abs_pow,abs_neg,
      abs_of_nonneg (sq_nonneg z),abs_of_pos (show 0 < 1+z^2 by positivity)]
    exact (div_le_self (by positivity) (by linarith only [sq_nonneg z])).trans
      (pow_le_pow_left₀ (sq_nonneg z) (pow_le_pow_left₀ hz.1.le hz.2.le 2) n)
  have h0 : F 0 = 0 := by simp [F,pi12_poly_zero]
  rw [he,sub_zero,h0,sub_zero,abs_div,abs_of_pos hx,div_le_iff₀ hx] at hl
  rw [pow_succ,pow_mul]
  exact hl

/-- Numerator and positive denominator, without reduction by a gcd. -/
def pi12Pair (m : ℕ) : ℕ → ℤ × ℕ
  | 0 => (0,1)
  | n+1 =>
    let r := pi12Pair m n
    let d := (2*n+1)*m^(2*n+1)
    (r.1*d+(-1)^n*r.2,r.2*d)

theorem pi12_pair {m : ℕ} (hm : 0 < m) (n : ℕ) :
    0 < (pi12Pair m n).2 ∧
    pi12Poly n (m:ℝ)⁻¹ * (pi12Pair m n).2 = (pi12Pair m n).1 := by
  induction n with
  | zero => norm_num [pi12Pair,pi12Poly]
  | succ n ih =>
    let d := (2*n+1)*m^(2*n+1)
    have hd : 0 < d := by unfold d; positivity
    refine ⟨Nat.mul_pos ih.1 hd,?_⟩
    have he : (-1:ℝ)^n*((m:ℝ)⁻¹)^(2*n+1)/((2*n+1:ℕ):ℝ) * (d:ℝ) = (-1)^n := by
      unfold d
      rw [Nat.cast_mul,Nat.cast_pow,inv_pow]
      have hp : 0 < ((2*n+1:ℕ):ℝ) := by positivity
      field_simp
      exact mul_comm _ _
    change pi12Poly (n+1) (m:ℝ)⁻¹ * (↑((pi12Pair m n).2*d):ℝ) =
      (↑((pi12Pair m n).1*d+(-1)^n*(pi12Pair m n).2:ℤ):ℝ)
    rw [pi12Poly,Nat.cast_mul,Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_pow,
      Int.cast_neg,Int.cast_one,Int.cast_natCast,Int.cast_natCast,add_mul,
      ← mul_assoc,ih.2,mul_left_comm _ (↑(pi12Pair m n).2:ℝ) _,he,mul_comm _ ((-1:ℝ)^n)]

abbrev Pi12Round (m n a : ℕ) : Prop :=
  (a:ℤ)*(pi12Pair m n).2 ≤ 10^99*(pi12Pair m n).1 ∧
  10^99*(pi12Pair m n).1 ≤ ((a:ℤ)+1)*(pi12Pair m n).2

theorem pi12_enclose {m n a : ℕ} (hm : 0 < m) (hr : Pi12Round m n a)
    (he : ((m:ℝ)⁻¹)^(2*n+1) ≤ 2000/10^99) :
    ((a:ℝ)-2000)/10^99 ≤ arctan (m:ℝ)⁻¹ ∧ arctan (m:ℝ)⁻¹ ≤ ((a:ℝ)+2001)/10^99 := by
  obtain ⟨hd,hv⟩ := pi12_pair hm n
  have hd' : 0 < ((pi12Pair m n).2:ℝ) := by exact_mod_cast hd
  have h1 : (a:ℝ)*(pi12Pair m n).2 ≤ 10^99*((pi12Pair m n).1:ℝ) := by exact_mod_cast hr.1
  have h2 : 10^99*((pi12Pair m n).1:ℝ) ≤ ((a:ℝ)+1)*(pi12Pair m n).2 := by exact_mod_cast hr.2
  rw [← hv,← mul_assoc (10^99:ℝ)] at h1 h2
  have hu := le_of_mul_le_mul_right h1 hd'
  have hv' := le_of_mul_le_mul_right h2 hd'
  obtain ⟨ha,hb⟩ := abs_le.mp ((pi12_error n (show 0 < (m:ℝ)⁻¹ by positivity)).trans he)
  constructor <;> linarith only [ha,hb,hu,hv']

theorem pi12_five : Pi12Round 5 68
    197395559849880758370049765194790293447585103787852101517688940241033969978243785732697828037288031 := by
  decide +kernel

theorem pi12_large : Pi12Round 239 20
    4184076002074723864538214959285452741048065307631950827019612887181778341422893273782605813622908 := by
  decide +kernel

/-- The two endpoints are consecutive multiples of 10⁻⁹⁰. -/
theorem pi12_bounds :
    3.141592653589793238462643383279502884197169399375105820974944592307816406286208998628034825 ≤ Real.pi ∧
    Real.pi ≤ 3.141592653589793238462643383279502884197169399375105820974944592307816406286208998628034826 := by
  obtain ⟨h1,h2⟩ := pi12_enclose (by decide) pi12_five (by norm_num)
  obtain ⟨h3,h4⟩ := pi12_enclose (by decide) pi12_large (by norm_num)
  have hm := four_mul_arctan_inv_5_sub_arctan_inv_239
  norm_num at h1 h2 h3 h4 hm
  constructor <;> linarith only [h1,h2,h3,h4,hm]

end Selection
