import Rank8Shape
import Rank8Index
import Rank8Cut

noncomputable section
open Real SharpGap Set Finset
namespace Selection
variable {n : ℕ} {p v : Fin n → ℝ} {α β h a T η : ℝ} {i j k : Fin n}

variable [NeZero n]

theorem PriceSolution.rank_min_exception (hs : PriceSolution α h p v) (ha : 1 < α)
    (hm : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p)
    (hn : ¬smallEnd p) :
    (positiveSupport p).card ≤ 1 + rankN (rankR (α-1)) ∧
    ∀ l, 0 < p l → gaussianM p v (-v l) < rankU (α-1) := by
  obtain ⟨k,hk,ht⟩ := exists_min_image (positiveSupport p) p (card_pos.mp (support_pos hs.law))
  have hk' := mem_positiveSupport.mp hk
  obtain ⟨i,j,hj,hkj,hji,hne,hl⟩ :=
    rank_lower_pair hs.law (fun l h => ht l (mem_positiveSupport.mpr h)) hn
  obtain ⟨hr,hu⟩ := hs.rank_cut ha hk' hkj hji.le (hkj.trans_lt hji)
    (hs.rank_min_split ha hk' hkj hji hne hm)
  have hc := rankN_size hs.law (erase_subset k (positiveSupport p))
    (fun l h => hs.rank_le ha hj (hl l h)) hr.le
  rw [card_erase_of_mem hk] at hc
  refine ⟨by omega,?_⟩
  intro l h
  exact ((gaussianM_increasing hs.law v).monotone
    (neg_le_neg (hs.rank_le ha hk' (ht l (mem_positiveSupport.mpr h))))).trans_lt hu

theorem PriceSolution.rank_max_exception (hs : PriceSolution α h p v) (ha : 1 < α)
    (hp : ∀ l, 0 < p l)
    (hm : IsLocalMaxOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p)
    (hn : ¬rankUpper p) :
    n ≤ rankN (rankU (α-1)) ∧
    (∃ k, (∀ l, p k ≤ p l) ∧ (rankAbove p k).card ≤ rankN (rankR (α-1))) ∧
    ∀ l, 0 < p l → gaussianM p v (-v l) < rankU (α-1) := by
  obtain ⟨k,_,ht⟩ := exists_min_image univ p univ_nonempty
  have ht' (l) := ht l (mem_univ _)
  obtain ⟨i,j,hkj,hji,hne,hl⟩ := rank_upper_pair (fun l _ => ht' l) hp hn
  obtain ⟨hr,hu⟩ := hs.rank_cut ha (hp k) hkj.le hji (hkj.trans_le hji)
    (hs.rank_max_split ha (hp k) hkj hji hne hm)
  have hc := rankN_size hs.law (Subset.refl (positiveSupport p))
    (fun l _ => hs.rank_le ha (hp k) (ht' l)) hu.le
  rw [support_all_iff.mp hp] at hc
  refine ⟨hc,⟨k,ht',?_⟩,?_⟩
  · exact rankN_size hs.law (filter_subset _ _) (fun l h => hs.rank_le ha (hp j) (hl l h)) hr.le
  intro l _
  exact ((gaussianM_increasing hs.law v).monotone
    (neg_le_neg (hs.rank_le ha (hp k) (ht' l)))).trans_lt hu

end Selection
