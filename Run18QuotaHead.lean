import Run18QuotaChord

/-! If a law has no larger Rényi entropy than the binary vector,
its largest atom must be at least as large as the larger binary atom. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} {p : Fin n → ℝ} {a u v : ℝ}

theorem quota18_factor (ha : 1 < a) {x : ℝ} (hx : 0 ≤ x) :
    x^a = x^(a-1)*x := by
  rw [← Real.rpow_add_one' hx (by linarith : a-1+1 ≠ 0), sub_add_cancel]

theorem quota18_cap (ha : 1 < a) (hp : Law p) (s : Finset (Fin n))
    (hx : ∀ i ∈ s, p i ≤ v) :
    ∑ i ∈ s, (p i)^a ≤ v^(a-1) * ∑ i ∈ s, p i := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [quota18_factor ha (hp.1 i)]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hp.1 i) (hx i hi)
    (sub_nonneg.mpr ha.le)) (hp.1 i)

theorem quota18_merge (ha : 1 < a) (hp : Law p) (i : Fin n) :
    ∑ k, (p k)^a ≤ (p i)^a + (1-p i)^a := by
  let s := Finset.univ.erase i
  have he : ∑ k ∈ s, p k = 1-p i := eq_sub_of_add_eq
    ((Finset.sum_erase_add _ p (Finset.mem_univ i)).trans hp.2)
  have h := quota18_cap ha hp s (v := 1-p i)
    (fun j hj => (Finset.single_le_sum (f := p) (fun k _ => hp.1 k) hj).trans_eq he)
  rw [he, ← quota18_factor ha (sub_nonneg.mpr (law_le_one hp i))] at h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  exact add_le_add le_rfl h

theorem quota18_head (ha : 1 < a) (hp : Law p) (hu : u ∈ Ioo (0:ℝ) (1/2))
    (he : u^a+(1-u)^a ≤ ∑ i, (p i)^a) {i : Fin n} (hi : ∀ k, p k ≤ p i) :
    1-u ≤ p i := by
  have hv : u < 1 := by linarith only [hu.2]
  have hx : u < p i := by
    by_contra! h
    have hc := quota18_cap ha hp Finset.univ (v := 1/2)
      (fun k _ => (hi k).trans (h.trans hu.2.le))
    rw [hp.2,mul_one] at hc
    have hl := quota18_power (x := 1/2) ha hu.1.le hv.le
      ⟨hu.2,by linarith only [hu.2]⟩
    rw [show (1:ℝ)-1/2=1/2 by norm_num, quota18_factor ha (by norm_num : (0:ℝ) ≤ 1/2)] at hl
    linarith only [hl,he,hc]
  exact le_of_not_gt fun h => (quota18_power ha hu.1.le hv.le ⟨hx,h⟩).not_le
    (he.trans (quota18_merge ha hp i))

end Selection
