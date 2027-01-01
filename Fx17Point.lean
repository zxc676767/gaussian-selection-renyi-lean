import Fx17Bound
import Fold17Table

noncomputable section
open Finset
namespace Selection

def fx17Arg (x : ℤ) : ℝ := (x:ℝ)/fx17D

theorem fx17_point (j i : ℕ) : fx17Arg (fx17X j i) = (fold17Q j i:ℝ) := by
  unfold fx17Arg fx17D fx17X fold17Q quad17B
  push_cast
  ring

theorem fx17_size {j i : ℕ} (hj : j < 2592) (hi : i < 64) :
    |fx17Arg (fx17X j i)| ≤ 20 := by
  have he : (fold17Q j i:ℝ) = quad17X i-(j:ℝ)/192 := by
    unfold fold17Q quad17X
    push_cast
    rfl
  have h := abs_le.mp (quad17_sites_real hi).1
  have hl : (j:ℝ) < 2592 := by exact_mod_cast hj
  rw [fx17_point,he,abs_le]
  constructor <;> linarith only [hl,h,Nat.cast_nonneg (α := ℝ) j]

theorem fx17_arg (x : ℤ) :
    ((x.natAbs^2:ℕ):ℝ)/((2*fx17D^2:ℕ):ℝ) = (fx17Arg x)^2/2 := by
  have hs : ((x.natAbs:ℝ))^2 = (x:ℝ)^2 := by
    have h : (x.natAbs:ℝ) = |(x:ℝ)| := by rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    rw [h,sq_abs]
  rw [Nat.cast_pow,hs,Nat.cast_mul,Nat.cast_pow,fx17Arg,div_pow]
  norm_num
  ring

theorem fx17_approx {r : ℕ} {x : ℤ} (hx : |fx17Arg x| ≤ 20)
    (hu : 0 < fx17Calc r x) :
    |fx17Out (fx17Calc r x) -
      ∑ i ∈ range 672, fx17Coef r ((fx17Arg x)^2/2) i| ≤ 1/10^80 := by
  have hy : ((x.natAbs^2:ℕ):ℝ)/((2*fx17D^2:ℕ):ℝ) ≤ 200 := by
    rw [fx17_arg]
    linarith only [sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2]
  have h := fx17_bound (by unfold fx17D; positivity) hy hu
  rw [fx17_arg] at h
  exact h

theorem fx17_p_series {x : ℤ} (hx : |fx17Arg x| ≤ 20)
    (hu : 0 < fx17Calc 2 x) :
    |fx17Out (fx17Calc 2 x) - tri8Poly 672 (-((fx17Arg x)^2)/2)| ≤ 1/10^80 := by
  have h := fx17_approx hx hu
  simp only [fx17Coef,fx17Term,tri8Poly,neg_div,Nat.cast_add,Nat.cast_one] at h ⊢
  exact h

theorem fx17_f_series {x : ℤ} (hx : |fx17Arg x| ≤ 20)
    (hu : 0 < fx17Calc 0 x) :
    |fx17Out (fx17Calc 0 x) - tri8Trunc 672 (-((fx17Arg x)^2)/2)| ≤ 1/10^80 := by
  have h := fx17_approx hx hu
  simp only [fx17Coef,fx17Term,tri8Trunc,zero_mul,zero_add,Nat.cast_one,div_one,neg_div] at h ⊢
  exact h

end Selection
