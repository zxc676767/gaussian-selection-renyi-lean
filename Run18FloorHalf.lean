import Run18FloorRoot
import Run18FloorAtom
import Mathlib.Data.Complex.ExponentialBounds

noncomputable section
open Real Finset
namespace Selection

theorem floor18_z_two : 2 < floor18Z := by
  have h : floor18G 2 < 0 := by
    apply sub_neg.mpr
    rw [lt_log_iff_exp_lt (by norm_num),show (2:ℝ)/2 = 1 by norm_num]
    linarith only [Real.exp_one_lt_d9]
  by_contra! he
  exact h.not_le (floor18_root.2.2.symm.trans_le
    (floor18_right.monotoneOn floor18_root.1.le (show (2:ℝ) ∈ Set.Ici 1 by
      show (1:ℝ) ≤ 2; norm_num) he))

theorem floor18_half {n : ℕ} {p : Fin n → ℝ} {b h c : ℝ} {i : Fin n}
    (ht : Floor18Atom p i c) (he : entropy (1+b) p = h)
    (hb : 0 < b) (hu : b ≤ 1/4) (hz : floor18Z ≤ 2*b*h) :
    p i ≤ 1/2 := by
  have hs : (p i)^(1+b) ≤ exp ((1-(1+b))*h) := by
    rw [← (entropy_fiber_eq_power ht.law (show 1 < 1+b by linarith only [hb]) h).mp he]
    exact single_le_sum (f := fun j => (p j)^(1+b))
      (fun j _ => (rpow_pos_of_pos (ht.pos j) _).le) (mem_univ i)
  by_contra! hp
  rw [rpow_def_of_pos (ht.pos i),exp_le_exp] at hs
  have hh := log_lt_log (by norm_num : (0:ℝ) < 1/2) hp
  rw [log_div one_ne_zero (by norm_num),log_one] at hh
  have hi : -(3/4) < log (p i) := by linarith only [hh,Real.log_two_lt_d9]
  linarith only [mul_lt_mul_of_pos_right hi (show 0 < 1+b by positivity),hs,hu,
    floor18_z_two,hz]

end Selection
