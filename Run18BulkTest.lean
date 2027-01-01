import Run18GroupUniform

/-! Sufficient scalar condition for a uniform group test. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


def Bulk18Test (k a R T δ t : ℝ) : Prop :=
  let V := value18L k-t
  let A := group18Slope a R * V - bin18Lambda
  0 ≤ t ∧ 0 ≤ V ∧ 0 ≤ A ∧ T*V+group18Error k+clip10U t < A*δ

theorem Bulk18Test.test {k a R T δ t : ℝ} (hc : Bulk18Test k a R T δ t) :
    Group18Test k a R T δ := by
  obtain ⟨ht,hv,ha,he⟩ := hc
  intro n inst hn hk p q b hp hq hd hb ho hm hh h₀ hr hq'
  have hw : group18Width n t = value18L k-t := by rw [group18Width,hk]
  have h := group18_winner hn hp hq hd hb ho hm hh h₀ hr ht (hv.trans_eq hw.symm)
  rw [hw,hk] at h
  by_contra! hu
  exact he.not_le (((mul_le_mul_of_nonneg_left hu ha).trans h).trans
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hq' hv) le_rfl) le_rfl))

end Selection
