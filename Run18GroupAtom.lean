import Run18MixStep

/-! The loss of power at a single probability controls its
contribution to Shannon entropy. Zero probabilities are allowed. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


def Group18Bound {n : ℕ} (p : Fin n → ℝ) (R : ℝ) : Prop :=
  ∀ i, 0 < p i → -log (p i) ≤ R

theorem group18_atom {x b R : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1) (hb : 0 < b)
    (hr : 0 < x → -log x ≤ R) :
    b*(-(x * log x)) ≤ (1+b*R)*(x-x^(1+b)) := by
  rcases hx.eq_or_lt with he|hp
  · subst x
    rw [zero_rpow (by linarith only [hb] : (1:ℝ)+b ≠ 0)]
    simp
  let z := -log x * b
  have hr' : z ≤ b*R := by
    simpa only [z,mul_comm b] using mul_le_mul_of_nonneg_right (hr hp) hb.le
  have he : x^b = exp (-z) := by
    rw [rpow_def_of_pos hp]
    unfold z
    congr 1
    ring
  have hh : (1+z)*x^b ≤ 1 := by
    rw [he]
    calc
      _ ≤ exp z * exp (-z) := mul_le_mul_of_nonneg_right
        (by linarith only [add_one_le_exp z]) (exp_pos _).le
      _ = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  have ht : z ≤ (1+z)*(1-x^b) := by linarith only [hh]
  have hl : 0 ≤ 1-x^b := sub_nonneg.mpr (rpow_le_one hp.le hu hb.le)
  have hv := ht.trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl hr') hl)
  rw [rpow_add hp,rpow_one]
  calc
    _ = x*z := by unfold z;ring
    _ ≤ x*((1+b*R)*(1-x^b)) := mul_le_mul_of_nonneg_left hv hp.le
    _ = _ := by ring

end Selection
