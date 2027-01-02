import Run18DilationBase

/-! A supporting line for the change of integer multiplicity. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {m l : ℕ} {a b : ℝ}

theorem dilation18_nat (hl : 1 < l) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a^l + l*a^(l-1)*(b-a) ≤ b^l := by
  have h1 : (1:ℝ) < l := by exact_mod_cast hl
  have ht := power_tangent h1 ha hb
  rw [powerD,show (l:ℝ)-1 = ↑(l-1 : ℕ) by rw [Nat.cast_sub (by omega),Nat.cast_one],
    Real.rpow_natCast,Real.rpow_natCast,Real.rpow_natCast] at ht
  exact ht

theorem dilation18_line (hm : 0 < m) (hl : m < l) (ha : a ∈ Ioc 0 1) (hb : 0 ≤ b) :
    1-b^l ≤ 1-a^m + ((l:ℝ)*(1-b)-(m:ℝ)*(1-a))*(dilation18Base m l a)^(l-1) := by
  have ht := dilation18_nat (by omega : 1 < l) (dilation18_base hm hl.le ha).1.le hb
  have hp := dilation18_power hm hl.le ha
  have he : (l:ℝ)*(b-dilation18Base m l a) = (m:ℝ)*(1-a)-(l:ℝ)*(1-b) := by
    have h0 : 0 < (l:ℝ) := Nat.cast_pos.mpr (hm.trans hl)
    unfold dilation18Base
    field_simp
    ring
  rw [mul_right_comm (l:ℝ),he] at ht
  linarith only [ht,hp]

end Selection
