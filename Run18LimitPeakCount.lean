import Run18LimitPeakSize

/-! The exact value and number of labelled winners at all masses
for the upper comparison of Theorem 29. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {c : ℕ} {p : Fin (c+1) → ℝ} {i j : Fin (c+1)} {m t : ℝ}


theorem limitpeak18_finite (hc : 1 ≤ c) (hm : 0 < m) :
    (limitpeak18Maxima c m).Finite := by
  rcases lt_trichotomy m (splitgain18Threshold c) with hl|he|hh
  · rw [limitpeak18_below hc hm hl]
    exact finite_singleton _
  · rw [limitpeak18_tie hc hm he]
    exact (finite_singleton _).union (finite_range _)
  rw [limitpeak18_above hc hm hh]
  exact finite_range _

theorem limitpeak18_card (hc : 1 ≤ c) (hm : 0 < m) :
    (limitpeak18Maxima c m).ncard =
      if m < splitgain18Threshold c then 1
      else if splitgain18Threshold c < m then c+1
      else if c = 1 then 1 else c+2 := by
  rcases lt_trichotomy m (splitgain18Threshold c) with hl|he|hh
  · rw [if_pos hl,limitpeak18_below hc hm hl,ncard_singleton]
  · rw [if_neg he.not_lt,if_neg he.symm.not_lt]
    by_cases hc1 : c = 1
    · subst c
      rw [Nat.cast_one,splitgain18_two] at he
      rw [if_pos rfl,he,limitpeak18_double,ncard_singleton]
    rw [if_neg hc1,limitpeak18_tie_count (by omega) hm he]
  have hc' : 1 ≤ (c:ℝ) := by exact_mod_cast hc
  have ht := limitpeak18_strict hc ((splitgain18_admissible hc').trans_lt hh)
  rw [if_neg (not_lt_of_ge hh.le),if_pos hh,limitpeak18_above hc hm hh,limitpeak18_range _ ht]

theorem limitpeak18_value (hc : 1 ≤ c) (hm : 0 < m) :
    IsGreatest (shiftpair18Cost '' shiftpair18Set (c+1) m)
      (if m ≤ splitgain18Threshold c then
         ((c:ℝ)+1)*shiftpair18F (m/((c:ℝ)+1))
       else shiftpair18F (splitgain18Big c m)+c*shiftpair18F (1/splitgain18Big c m)) := by
  have win : ∀ q ∈ limitpeak18Maxima c m,
      IsGreatest (shiftpair18Cost '' shiftpair18Set (c+1) m) (shiftpair18Cost q) := by
    rintro q ⟨hq,ho⟩
    refine ⟨⟨_,hq,rfl⟩,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    exact isMaxOn_iff.mp ho _ hp
  split_ifs with hl
  · have h := win _ (limitpeak18_small hc hm hl)
    simpa only [shiftpair18Cost,limitpeak18Equal,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] using h
  have h := win _ (limitpeak18_large hc hm ((lt_of_not_ge hl).le) 0)
  have he := limitpeak18_sum (splitgain18Big c m) (0 : Fin (c+1)) shiftpair18F
  change shiftpair18Cost _ = _ at he
  rw [he] at h
  exact h

end Selection
