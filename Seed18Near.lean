import Cut18Exact

/-! A strict Shannon comparison persists on an interval of orders.
In particular the argument works across faces of different sizes. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p q : Fin n → ℝ}

def seed18Moment (p : Fin n → ℝ) (a : ℝ) := ∑ i, p i ^ a
def seed18Sum (p : Fin n → ℝ) := ∑ i, p i * log (p i)

theorem seed18_diff (hp : Law p) :
    HasDerivAt (seed18Moment p) (seed18Sum p) 1 := by
  refine HasDerivAt.sum (u := Finset.univ) (A := fun i x => p i ^ x)
    (A' := fun i => p i * log (p i)) ?_
  intro i _
  dsimp only
  rcases (hp.1 i).eq_or_lt with h|h
  · rw [←h,zero_mul]
    apply (hasDerivAt_const (1:ℝ) (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds zero_lt_one] with x hx
    exact zero_rpow (show (0:ℝ) < x from hx).ne'
  simpa only [rpow_one] using (hasStrictDerivAt_const_rpow h 1).hasDerivAt

theorem seed18_near (hp : Law p) (hq : Law q) (hs : seed18Sum q < seed18Sum p) :
    ∀ᶠ a in 𝓝[>] (1:ℝ), entropy a p < entropy a q := by
  have h := (seed18_diff hp).sub (seed18_diff hq)
  have ht := ((hasDerivAt_iff_tendsto_slope.mp h).mono_left
    (nhdsGT_le_nhdsNE 1)).eventually (Ioi_mem_nhds (sub_pos.mpr hs))
  filter_upwards [ht,self_mem_nhdsWithin] with a ha he
  change 1 < a at he
  rw [slope_def_field] at ha
  have h0 : seed18Moment p 1 - seed18Moment q 1 = 0 := by
    simp [seed18Moment,hp.2,hq.2]
  have h' := sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr he)).mp ha)
  change seed18Moment p 1 - seed18Moment q 1 < seed18Moment p a - seed18Moment q a at h'
  rw [h0] at h'
  rw [entropy,entropy,div_eq_mul_inv,div_eq_mul_inv]
  exact mul_lt_mul_of_neg_right (log_lt_log (power_sum_pos hq a) (sub_pos.mp h'))
    (inv_lt_zero.mpr (sub_neg.mpr he))

end Selection
