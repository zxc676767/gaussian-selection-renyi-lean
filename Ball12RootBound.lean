import Ball12Product
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
namespace Selection

def ball12T (d : Bool) : ℝ := if d then 1/16 else 1/4

theorem ball12_width (d : Bool) : (ball12Width d).Valid (ball12T d) := by
  cases d <;> norm_num [ball12T,ball12Width,Ball12.Valid,ball12S]

theorem ball12_root {p : Ball12} {v : ℝ} {u : ℕ} (hp : p.Valid v) (hv : 0 < v)
    (hb : ball12Brackets p u = true) :
    (ball12Root u).Valid (v ^ ((1:ℝ)/16)) := by
  simp only [ball12Brackets,decide_eq_true_eq] at hb
  have hl : ((u:ℝ)-10^22)^16 ≤ ((p.m:ℝ)-p.r)*(ball12S:ℝ)^15 := by
    exact_mod_cast hb.2.1
  have hu : ((p.m:ℝ)+p.r)*(ball12S:ℝ)^15 ≤ ((u:ℝ)+10^22)^16 := by
    exact_mod_cast hb.2.2
  have hs := ball12_pos
  obtain ⟨pl,pu⟩ := abs_le.mp hp
  have hs15 := pow_nonneg hs.le 15
  have he : ((ball12S:ℝ)*v^((1:ℝ)/16))^16 = ((ball12S:ℝ)*v)*(ball12S:ℝ)^15 := by
    rw [mul_pow,←Real.rpow_mul_natCast hv.le,show (1:ℝ)/16*(16:ℕ) = 1 by norm_num,Real.rpow_one]
    ring
  have hl' := hl.trans (mul_le_mul_of_nonneg_right
    (show (p.m:ℝ)-p.r ≤ (ball12S:ℝ)*v by linarith only [pl]) hs15)
  have hu' := (mul_le_mul_of_nonneg_right
    (show (ball12S:ℝ)*v ≤ (p.m:ℝ)+p.r by linarith only [pu]) hs15).trans hu
  rw [←he] at hl' hu'
  have l := le_of_pow_le_pow_left₀ (by decide : (16:ℕ) ≠ 0) (by positivity) hl'
  have r := le_of_pow_le_pow_left₀ (by decide : (16:ℕ) ≠ 0) (by positivity) hu'
  simp only [Ball12.Valid,ball12Root,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat,abs_le]
  constructor <;> linarith only [l,r]

theorem ball12_power {p : Ball12} {v : ℝ} {u : ℕ} (hp : p.Valid v) (hv : 0 < v)
    (hb : ball12Brackets p u = true) (d : Bool) :
    (ball12Power d u).Valid (v ^ ball12T d) := by
  have h := ball12_root hp hv hb
  cases d
  · have h4 := h.quarter
    rw [←Real.rpow_mul_natCast hv.le,show (1:ℝ)/16*(4:ℕ) = 1/4 by norm_num] at h4
    exact h4
  · exact h

end Selection
