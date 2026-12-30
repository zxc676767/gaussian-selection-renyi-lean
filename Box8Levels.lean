import Rank8Elementary
import Gap8Cent

noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} {α β h : ℝ} {p v : Fin n → ℝ}

theorem PriceSolution.box8_stationary (hs : PriceSolution α h p v)
    (ha : 1 < α) (hu : 2 < (positiveMasses p).card) :
    (positiveSupport p).card ≤ rankN (rankU (α-1)) ∧
    ∀ l, 0 < p l → gaussianM p v (-v l) < rankU (α-1) := by
  by_contra hf
  refine (not_lt_of_ge (hs.two_of_unequal_secants ha ?_)) hu
  intro i j k hk hkj hji he _
  obtain ⟨T,η,hq⟩ := hs.affine ha
  have heq := (hs.rank_slope ha hq (hk.trans hkj) hji).trans (hs.rank_slope ha hq hk hkj).symm
  have hand := (hs.rank_cut ha hk hkj.le hji.le (hkj.trans hji) heq.le).2
  refine hf ⟨rankN_size hs.law (Finset.Subset.refl (positiveSupport p))
    (fun l hl => (he l (mem_positiveSupport.mp hl)).1) hand.le,?_⟩
  intro l hl
  exact ((gaussianM_increasing hs.law v).monotone (neg_le_neg (he l hl).1)).trans_lt hand

theorem box8_tail (hb : 1/100 ≤ β) : rankU β ≤ 156 := by
  have hp : 0 < β := by linarith only [hb]
  apply (rank_tail_bound hp).trans
  have hπ : √(2*π) ≤ 2.52 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num,by linarith only [Real.pi_lt_d2]⟩
  have hr : rankR β ≤ 30 := by
    have hl : 1/10 ≤ √β := by
      rw [Real.le_sqrt (by norm_num) hp.le]
      linarith only [hb]
    rw [rankR,div_le_iff₀ (sqrt_pos.mpr hp)]
    linarith only [hl]
  have hq : √(2*π)/(2*β) ≤ 126 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hπ,hb]
  unfold rankTail
  linarith only [hr,hq]

theorem PriceSolution.box8_large_three (hs : PriceSolution α h p v) (ha : 1 < α)
    (hn : rankElementary 156 < ((positiveSupport p).card:ℝ)) :
    (positiveMasses p).card ≤ 3 := by
  by_contra! h
  rcases le_total (α-1) (1/100) with hb|hb
  · exact not_lt_of_ge (hs.gap8_cent_three ha (Or.inl hb)) h
  have hc := (hs.box8_stationary ha (by omega)).1
  have hl := rank_index_bound (by norm_num) (box8_tail hb)
  exact not_lt_of_ge ((Nat.cast_le.mpr hc).trans hl) hn

end Selection
