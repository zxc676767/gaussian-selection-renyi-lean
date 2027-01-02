import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! A power sum controls the largest probability without using stationarity. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {a b c β K L M r : ℝ}

theorem anglebound18_term (ha : 1 < α) (hx : 0 < b) (hy : b ≤ a) :
    b^α ≤ b * a^(α-1) := by
  have he : b^α = b * b^(α-1) := by
    rw [Real.rpow_sub_one hx.ne']
    field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le hy (sub_pos.mpr ha).le) hx.le

theorem anglebound18_max (ha : 1 < α) (hk : 0 < K) (hl : 0 ≤ L) (hm : 0 ≤ M)
    (hc : 0 < c) (hcb : c < b) (hba : b < a) (hs : K*a+L*b+M*c=1)
    (he : K*a^α+L*b^α+M*c^α = exp ((1-α)*h)) :
    exp (-h) ≤ a := by
  have hb := hc.trans hcb
  have hp := hb.trans hba
  have ht : exp ((1-α)*h) ≤ a^(α-1) := by
    rw [← he]
    calc
      _ ≤ K*(a*a^(α-1))+L*(b*a^(α-1))+M*(c*a^(α-1)) :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left (anglebound18_term ha hp le_rfl) hk.le)
          (mul_le_mul_of_nonneg_left (anglebound18_term ha hb hba.le) hl))
          (mul_le_mul_of_nonneg_left (anglebound18_term ha hc (hcb.trans hba).le) hm)
      _ = (K*a+L*b+M*c)*a^(α-1) := by ring
      _ = _ := by rw [hs,one_mul]
  by_contra! hlt
  have hz := Real.rpow_lt_rpow hp.le hlt (sub_pos.mpr ha)
  rw [← Real.exp_mul,show -h*(α-1) = (1-α)*h by ring] at hz
  exact (not_lt_of_ge ht) hz

end Selection
