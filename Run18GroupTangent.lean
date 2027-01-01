import Run18GroupAtom

/-! A power-sum comparison turns the entropy of a normalized
block into a lower bound on its excess mass over the single leader. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


def group18Slope (a R : ℝ) := (a-1)/(a*(1+(a-1)*R))

theorem group18_tangent {x b a : ℝ} (hx : 0 ≤ x) (hb : 0 < b) (ha : 1 < a) :
    b^a + a*b^(a-1)*(x-b) ≤ x^a := by
  have ht := one_add_mul_self_le_rpow_one_add (s := x/b-1)
    (by linarith only [div_nonneg hx hb.le]) ha.le
  rw [show 1+(x/b-1) = x/b by ring,div_rpow hx hb.le,le_div_iff₀ (rpow_pos_of_pos hb a)] at ht
  apply le_trans _ ht
  rw [rpow_sub hb,rpow_one]
  exact le_of_eq (by field_simp;ring)

theorem group18_scalar {x b a R H S T : ℝ} (hx : 0 ≤ x) (hb : 0 < b)
    (ha : 1 < a) (hR : 0 ≤ R)
    (hs : (a-1)*H ≤ (1+(a-1)*R)*(1-S)) (ht : x^a ≤ b^a*S + T) :
    group18Slope a R * (b*H) - T/(a*b^(a-1)) ≤ b-x := by
  have h₁ := sub_pos.mpr ha
  have h₂ := zero_lt_one.trans ha
  have hp : 0 < a*b^(a-1) := by positivity
  have hd : 0 < 1+(a-1)*R := by positivity
  have hl := group18_tangent hx hb ha
  have hm : b^a*((a-1)*H/(1+(a-1)*R)) ≤ b^a*(1-S) :=
    mul_le_mul_of_nonneg_left ((div_le_iff₀ hd).mpr (by rwa [mul_comm (1-S)]))
      (rpow_nonneg hb.le _)
  apply le_of_mul_le_mul_right _ hp
  rw [sub_mul,div_mul_cancel₀ _ hp.ne']
  have he : group18Slope a R * (b*H) * (a*b^(a-1)) =
      b^a*((a-1)*H/(1+(a-1)*R)) := by
    rw [group18Slope,rpow_sub hb,rpow_one]
    field_simp
    ring
  rw [he]
  linarith only [hl,ht,hm]

end Selection
