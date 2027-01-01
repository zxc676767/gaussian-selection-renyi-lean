import Circle12Index
import Mathlib.Tactic.FieldSimp

noncomputable section
open Finset
namespace Selection

/-- Rational upper bounds for the off-center interpolation weights,
rounded upwards in units of one millionth. -/
def circle12Scale (i : ℕ) := (2*circle12Rad i-1)*circle12Den i
def circle12W (i : ℕ) := if i = 11 then 1000000 else
  1593350922240000 * 1000000 / circle12Scale i + 1
def circle12Inc (i : ℕ) := (521^circle12Rad i - 500^circle12Rad i)*500^(11-circle12Rad i)

theorem circle12_positive :
    ∀ i ∈ circle12Idx, 0 < circle12Den i := by decide +kernel

theorem circle12_ceil :
    ∀ i ∈ circle12Idx, i = 11 ∨ 1593350922240000*1000000 ≤ circle12W i*circle12Scale i := by
  decide +kernel

theorem circle12_scale_sum :
    ∑ i ∈ circle12Idx, circle12W i ≤ 3590000 := by decide +kernel

theorem circle12_inc_sum :
    ∑ i ∈ circle12Idx, circle12W i * circle12Inc i ≤ 162000*500^11 := by decide +kernel

def circle12w (i : ℕ) : ℝ := (circle12W i:ℝ)/1000000
def circle12r (i : ℕ) : ℝ := (521/500:ℝ)^circle12Rad i

theorem circle12_w_nonneg (i : ℕ) : 0 ≤ circle12w i := by unfold circle12w; positivity
theorem circle12_r_ge (i : ℕ) : 1 ≤ circle12r i :=
  one_le_pow₀ (by norm_num : (1:ℝ) ≤ 521/500)

theorem circle12_w_sum : ∑ i ∈ circle12Idx, circle12w i ≤ 3.59 := by
  unfold circle12w
  rw [← Finset.sum_div]
  have hh : ((∑ i ∈ circle12Idx, circle12W i):ℝ) ≤ 3590000 := by exact_mod_cast circle12_scale_sum
  linarith only [hh]

theorem circle12_increment {i : ℕ} (hi : i ∈ circle12Idx) :
    (circle12Inc i:ℝ) = (circle12r i-1)*500^11 := by
  have he : 500^circle12Rad i ≤ (521:ℕ)^circle12Rad i := by gcongr; norm_num
  have hf : (500:ℝ)^(circle12Rad i)*500^(11-circle12Rad i) = 500^11 := by
    rw [← pow_add,Nat.add_sub_of_le (circle12_abs_le hi)]
  rw [circle12Inc,Nat.cast_mul,Nat.cast_sub he,circle12r,div_pow,← hf]
  push_cast
  have hn : (500:ℝ) ^ circle12Rad i ≠ 0 := by positivity
  field_simp
  ring

theorem circle12_w_inc :
    ∑ i ∈ circle12Idx, circle12w i * (circle12r i-1) ≤ 0.162 := by
  have hb : ((∑ i ∈ circle12Idx, circle12W i * circle12Inc i):ℝ) ≤ 162000*500^11 := by
    exact_mod_cast circle12_inc_sum
  have he : ((∑ i ∈ circle12Idx, circle12W i * circle12Inc i):ℝ) =
      (∑ i ∈ circle12Idx, circle12w i * (circle12r i-1)) * (1000000*500^11) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [circle12_increment hi,circle12w]
    ring
  rw [he] at hb
  linarith only [hb]

end Selection
