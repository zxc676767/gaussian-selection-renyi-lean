import Run18GroupAtom
import Orbit12Mix

/-! Summed entropy loss and its exact scaling under a disjoint mixture. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p q u : Fin n → ℝ} {a b R x y : ℝ}

theorem group18_sum (hp : Law p) (hr : Group18Bound p R) (ha : 1 < a) :
    (a-1)*mix18H p ≤ (1+(a-1)*R)*(1-∑ i, p i^a) := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    group18_atom (hp.1 i) (law_le_one hp i) (sub_pos.mpr ha) (hr i))
  rw [← Finset.mul_sum,Finset.sum_neg_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,
    hp.2] at h
  simpa only [mix18H,show 1+(a-1)=a by ring] using h

theorem group18_power (hp : Law p) (hq : Law q)
    (hd : Disjoint (positiveSupport p) (positiveSupport q))
    (hb : b ∈ Ioo (0:ℝ) 1) (ha : 1 < a) :
    (∑ i, (mix18P b p q i)^a) =
      b^a*(∑ i, p i^a) + (1-b)^a*(∑ i, q i^a) := by
  have h₀ := zero_rpow (zero_lt_one.trans ha).ne'
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rcases (hp.1 i).eq_or_lt with h|h
  · simp only [mix18P,← h,mul_zero,zero_add,h₀,mul_rpow (sub_nonneg.mpr hb.2.le) (hq.1 i)]
  simp only [mix18P,mix18_other hq hd h,mul_zero,add_zero,h₀,mul_rpow hb.1.le (hp.1 i)]

theorem group18_match (hp : Law p) (hq : Law q)
    (hd : Disjoint (positiveSupport p) (positiveSupport q))
    (hb : b ∈ Ioo (0:ℝ) 1) (ha : 1 < a) (hu : Law u) (ht : TwoMass u 1 (n-1) x y)
    (hh : entropy a (mix18P b p q) ≤ entropy a u) :
    x^a ≤ b^a*(∑ i, p i^a) + (1-b)^a*(∑ i, q i^a) := by
  have h := (orbit12_power ha (mix18_law hp hq (Ioo_subset_Icc_self hb)) hu).mp hh
  rw [group18_power hp hq hd hb ha,
    ht.sum (fun z : ℝ => z^a) (zero_rpow (zero_lt_one.trans ha).ne'),
    Nat.cast_one,one_mul] at h
  exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _)
    (rpow_nonneg ht.1.le _))).trans h

end Selection
