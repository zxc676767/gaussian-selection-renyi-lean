import Run18LimitPeakCost

/-! The smaller quadratic root never provides an additional maximizer. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {c : ℕ} {p : Fin (c+1) → ℝ} {i j : Fin (c+1)} {m t : ℝ}

theorem limitpeak18_necessary (hc : 1 ≤ c) (hm : 0 < m)
    (ho : p ∈ limitpeak18Maxima c m) :
    p = limitpeak18Equal c m ∨
      (splitgain18Threshold c ≤ m ∧
        ∃ i, p = limitpeak18Split (splitgain18Big c m) i) := by
  have hc' : 1 ≤ (c:ℝ) := by exact_mod_cast hc
  rcases shiftpair18_shape ho.1 ho.2 with he|⟨i,hi,hp⟩
  · left
    funext j
    simpa only [limitpeak18Equal,Nat.cast_add,Nat.cast_one] using he j
  have h : p = limitpeak18Split (p i) i := by
    funext k
    by_cases hk : k = i
    · simp [limitpeak18Split,hk]
    exact (hp k hk).trans (if_neg hk).symm
  have he : splitgain18M c (p i) = m := by
    calc
      _ = ∑ k, limitpeak18Split (p i) i k := (limitpeak18_sum (p i) i (fun x => x)).symm
      _ = ∑ k, p k := congrArg (fun v : Fin (c+1) → ℝ => ∑ k, v k) h.symm
      _ = m := ho.1.2
  have hg : 0 ≤ splitgain18D c (p i) := by
    rw [← limitpeak18_diff he i,← h,sub_nonneg]
    exact isMaxOn_iff.mp ho.2 _ (limitpeak18_equal c hm)
  have ht := splitgain18_omit hc' hi hg
  obtain ⟨hl,hb⟩ := splitgain18_identify hc' ht.le he
  right
  refine ⟨le_of_not_gt (fun hu => ?_),i,?_⟩
  · rw [hb] at hg
    exact ((splitgain18_compare hc' hl).1.mpr hu).not_le hg
  rw [← hb]
  exact h

end Selection
