import Ball12Def
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
namespace Selection

theorem ball12_pos : (0:ℝ) < ball12S := by norm_num [ball12S]

theorem ball12_div {a b : ℤ} (hb : 0 < b) :
    (↑(a/b):ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ (↑(a/b):ℝ)+1 := by
  have h : 0 < (b:ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ h,div_le_iff₀ h]
  have h1 := Int.emod_nonneg a hb.ne'
  have h2 := Int.emod_lt_of_pos a hb
  have h3 := Int.emod_add_ediv a b
  have hl : a/b*b ≤ a := by linarith only [h1,h3]
  have hu : a ≤ (a/b+1)*b := by linarith only [h2,h3]
  exact ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩

theorem ball12_natAbs (z : ℤ) : (z.natAbs:ℝ) = |(z:ℝ)| := by
  rw [← Int.cast_abs,←Int.natCast_natAbs,Int.cast_natCast]

namespace Ball12

def Valid (A : Ball12) (x : ℝ) : Prop := |(ball12S:ℝ)*x-A.m| ≤ A.r

variable {A B : Ball12} {x y : ℝ}

theorem Valid.rad (h : A.Valid x) : (0:ℝ) ≤ A.r := (abs_nonneg _).trans h

theorem Valid.estimate (h : A.Valid x) : |(ball12S:ℝ)*x| ≤ (A.m.natAbs:ℝ) + A.r := by
  rw [ball12_natAbs,add_comm]
  exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans h)

theorem Valid.add (hx : A.Valid x) (hy : B.Valid y) : (A+B).Valid (x+y) := by
  change |(ball12S:ℝ)*(x+y)-↑(A.m+B.m)| ≤ ↑(A.r+B.r)
  rw [Int.cast_add,Int.cast_add,mul_add,add_sub_add_comm]
  exact (abs_add _ _).trans (add_le_add hx hy)

theorem Valid.sub (hx : A.Valid x) (hy : B.Valid y) : (A-B).Valid (x-y) := by
  change |(ball12S:ℝ)*(x-y)-↑(A.m-B.m)| ≤ ↑(A.r+B.r)
  rw [Int.cast_sub,Int.cast_add,mul_sub,sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add hx hy)

theorem Valid.mulZ (hx : A.Valid x) (z : ℤ) : (A.mulZ z).Valid (x*z) := by
  simp only [Valid,Ball12.mulZ,Int.cast_mul,Int.cast_natCast,ball12_natAbs,
    ←mul_assoc,←sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

theorem Valid.pad (hx : A.Valid x) (he : |y-x| ≤ 1/10^90) : A.pad.Valid y := by
  have h : |(ball12S:ℝ)*(y-x)| ≤ 1 := by
    rw [abs_mul,abs_of_pos ball12_pos]
    have := mul_le_mul_of_nonneg_left he ball12_pos.le
    exact this.trans (by norm_num [ball12S])
  simp only [Valid,Ball12.pad,Int.cast_add,Int.cast_one]
  rw [show (ball12S:ℝ)*y-A.m = ((ball12S:ℝ)*x-A.m) + (ball12S:ℝ)*(y-x) by ring]
  exact (abs_add _ _).trans (add_le_add hx h)

end Ball12
end Selection
