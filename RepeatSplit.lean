import PathDiagonal

/-! A tangent exchange within a repeated mass on the positive face. -/
noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} [NeZero n] {p c : Fin n → ℝ} {α h T η : ℝ} {i j k : Fin n}

theorem PriceSolution.repeated_min (hs : PriceSolution α h p c) (ha : 1 < α)
    (hi : 0 < p i) (hij : i ≠ j) (he : p i = p j) (hk : p i < p k)
    (hm : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p)
    (hc : ∀ l ∈ positiveSupport p, c l = η + T*(p l)^(α-1)) :
    1 ≤ T*((α-1)*(p i)^(α-1-1) * deriv (gaussianJ p c) (c i)) := by
  have hj : 0 < p j := he ▸ hi
  have hi' := mem_positiveSupport.mpr hi
  have hj' := mem_positiveSupport.mpr hj
  have hcij : c j = c i := by rw [hc j hj', hc i hi', he]
  let d : Fin n → ℝ := fun l => (if l = i then 1 else 0) - (if l = j then 1 else 0)
  have hd : ∑ l, d l = 0 := by simp [d, Finset.sum_sub_distrib]
  have hd' : ∑ l, (p l)^(α-1) * d l = 0 := by
    simp [d, mul_sub, Finset.sum_sub_distrib, mul_ite, he]
  have hz : ∀ l, p l = 0 → d l = 0 := by
    intro l hl
    have hn : l ≠ i := by rintro rfl; exact hi.ne' hl
    have hn' : l ≠ j := by rintro rfl; exact hj.ne' hl
    simp [d, hn, hn']
  have h := hs.tangent_min ha hi (hi.trans hk) hk.ne hm hc hd hd' hz
  have hsq (l : Fin n) : d l ^ 2 =
      (if l = i then (1:ℝ) else 0) + (if l = j then 1 else 0) := by
    by_cases hli : l = i
    · subst l
      simp [d, hij]
    by_cases hlj : l = j <;> simp [d, hli, hlj, hij.symm]
  unfold diagonalTest at h
  simp only [hsq, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', if_pos hi', if_pos hj', hcij, ← he] at h
  have hle : 1 / deriv (gaussianJ p c) (c i) ≤ T*(α-1)*(p i)^(α-1-1) := by
    linarith
  linarith [(div_le_iff₀ (gaussianJ_deriv_pos hs.law c (c i))).mp hle]

end Selection

