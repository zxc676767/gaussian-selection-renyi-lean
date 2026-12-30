import Cert8Pass
import Cert8Stable
import Cert8First

/-! Uniform certified approximation on 1472 subintervals. No external
input or floating point evaluation is used in the theorem. -/
noncomputable section
open Set
namespace Selection

theorem cert8_site_index {j : ℕ} (hj : j < 1472) : |(j:ℤ)-736| ≤ 736 := by
  rw [abs_le]
  omega

theorem cert8_boundary (j : ℕ) (hj : j ≤ 1472) :
    |cert8Approx (cert8Atlas j) 0 - gaussianOmega (cert8Site ((j:ℤ)-736) 0)| ≤
      1/10^108 + (j:ℝ)*(2*(1/10^71)) := by
  induction j with
  | zero =>
    rw [cert8Approx,cert8_val_zero,cert8_origin,cert8Site]
    push_cast
    rw [show ((-736:ℝ)+0)/32 = -23 by norm_num,zero_mul,add_zero,abs_sub_comm]
    exact cert8_first_error
  | succ j ih =>
    have hj' : j < 1472 := hj
    have h := cert8_verify hj'
    have he := cert8_stable (cert8_site_index hj') h (show (1:ℝ) ∈ Icc 0 1 from
      ⟨zero_le_one,le_rfl⟩)
    have hm := he.trans (add_le_add (ih hj'.le) le_rfl)
    have hv : cert8Approx (cert8Atlas j) 1 = cert8Approx (cert8Atlas (j+1)) 0 := by
      rw [cert8Approx,cert8_val_join h,cert8Approx,cert8_val_zero]
    have hx : cert8Site ((j:ℤ)-736) 1 = cert8Site ((↑(j+1:ℕ):ℤ)-736) 0 := by
      rw [cert8Site,cert8Site]
      push_cast
      ring
    rw [hv,hx] at hm
    apply hm.trans
    rw [Nat.cast_succ]
    exact le_of_eq (by ring)

theorem cert8_global {j : ℕ} (hj : j < 1472) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    |gaussianOmega (cert8Site ((j:ℤ)-736) t) - cert8Approx (cert8Atlas j) t| ≤ 1/10^67 := by
  rw [abs_sub_comm]
  apply (cert8_stable (cert8_site_index hj) (cert8_verify hj) ht).trans
  apply (add_le_add (cert8_boundary j hj.le) le_rfl).trans
  have h : (j:ℝ) ≤ 1472 := by exact_mod_cast hj.le
  linarith only [h]

end Selection
