import Run18DaggerScore

/-! Equal minor masses force a dimension-free logarithmic ratio bound. -/
noncomputable section
open Real SharpGap Set Finset
namespace Selection
variable {n : ℕ} [NeZero n] {h b : ℝ} {p v : Fin n → ℝ} {i j k : Fin n}

theorem PriceSolution.apex18_ratio (hs : PriceSolution (1+b) h p v)
    (hb : 0 < b) (hk : 0 < p k) (hkj : p k = p j) (hji : p j < p i) (hne : j ≠ k)
    (hm : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy (1+b) q = h ∧ positiveSupport q = positiveSupport p} p) :
    b*(log (p i)-log (p j)) ≤ log (1+2*dagger18Z) := by
  let S := gaussianM p v (-v j)
  have ha : 1 < 1+b := by linarith only [hb]
  have hj := hk.trans_eq hkj
  have hi := hj.trans hji
  have hv := hs.ordered ha hj hji
  have hp : 0 < S := gaussianM_pos hs.law v _
  have hw : b*S^2 ≤ dagger18Z := by
    apply dagger18_obstruction hb hp (sub_pos.mpr hv)
      (hs.floor18_necessary hb hk hkj hji hne hm)
    intro hl
    exact (mul_le_mul_of_nonneg_left (hs.dagger18_rate hi hv hl) hb.le).trans
      (hs.dagger18_upper hb hk hkj hji hne hm)
  obtain ⟨_,_,_,hc⟩ := hs.price
  have hx : v i-v j ≤ 2*S := by
    have he : -v j/2 ≤ S := hs.half_gap _
    linarith only [he,(hc i hi).1]
  have ht := hs.dagger18_upper hb hk hkj hji hne hm
  dsimp only at ht
  rw [dagger18_identity hs.law v hv.le,←hs.mass i hi,←hs.mass j hj] at ht
  refine ht.trans (log_le_log ?_ ?_)
  · exact add_pos zero_lt_one (mul_pos (mul_pos hb hp) (sub_pos.mpr hv))
  change 1+b*S*(v i-v j) ≤ _
  linarith only [hw,mul_le_mul_of_nonneg_left hx (mul_pos hb hp).le]

end Selection
