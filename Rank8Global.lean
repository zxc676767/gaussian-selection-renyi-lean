import Rank8Exceptions
import Rank8Mass
import TwoLevelRestrictedGaussian

noncomputable section
open Real SharpGap Set Finset
namespace Selection
variable {n : ℕ} {p v : Fin n → ℝ} {α β h a T η : ℝ} {i j k : Fin n}

variable [NeZero n]

def RankBox (p v : Fin n → ℝ) (β : ℝ) :=
  (∀ i j, 0 < p i → 0 < p j → |v i-v j| ≤ 2 * rankU β) ∧
  ∀ i, 0 < p i →
    1/2 * gaussianPhi (-(2 * rankU β)) ^ ((positiveSupport p).card-1) ≤ p i

theorem PriceSolution.rank_box (hs : PriceSolution α h p v)
    (hu : ∀ l, 0 < p l → gaussianM p v (-v l) < rankU (α-1)) : RankBox p v (α-1) := by
  obtain ⟨_,_,_,ht⟩ := hs.price
  have hd (a b : Fin n) (ha : 0 < p a) (hb : 0 < p b) :
      -(2 * rankU (α-1)) ≤ v a - v b := by
    linarith only [hu a ha,hs.half_gap (-v a),(ht b hb).1]
  refine ⟨fun i j hi hj => abs_le.mpr ⟨hd i j hi hj,by linarith only [hd j i hj hi]⟩,?_⟩
  intro i hi
  exact (rank_mass_floor hi (hd i · hi)).trans_eq (hs.mass i hi).symm

theorem rank_min_law (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p)
    (hn : ¬smallEnd p) :
    (positiveSupport p).card ≤ 1 + rankN (rankR (α-1)) ∧
    ∃ v, PriceSolution α h p v ∧ RankBox p v (α-1) := by
  obtain ⟨v,hs⟩ := min_solution ha hp he hm
  have hl : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact isMinOn_iff.mp hm q ⟨hq.1,hq.2.1⟩
  obtain ⟨hr,hu⟩ := hs.rank_min_exception ha hl hn
  exact ⟨hr,v,hs,hs.rank_box hu⟩

theorem rank_max_law (ha : 1 < α) (hh : 0 < h) (hp : Law p) (he : entropy α p = h)
    (hm : IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p)
    (hn : ¬rankUpper p) :
    (positiveSupport p).card = n ∧ n ≤ rankN (rankU (α-1)) ∧
    (∃ k, (∀ l, p k ≤ p l) ∧ (rankAbove p k).card ≤ rankN (rankR (α-1))) ∧
    ∃ v, PriceSolution α h p v ∧ RankBox p v (α-1) := by
  have ht : h < log n := by
    apply lt_of_le_of_ne (he.symm.trans_le (entropy_le_log hp ha))
    intro ht
    have heq := (entropy_eq_log_iff hp ha).mp (he.trans ht)
    apply hn
    exact ⟨rank_two_labels (y := (n:ℝ)⁻¹) (fun i _ => Or.inl (heq i)),
      fun i j hij => (hij.ne ((heq i).trans (heq j).symm)).elim⟩
  obtain ⟨v,hs,hf⟩ := max_solution ha hh ht hp he hm
  have hl : IsLocalMaxOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact isMaxOn_iff.mp hm q ⟨hq.1,hq.2.1⟩
  obtain ⟨hr,hk,hu⟩ := hs.rank_max_exception ha hf hl hn
  exact ⟨support_all_iff.mp hf,hr,hk,v,hs,hs.rank_box hu⟩

def rankDim (α h : ℝ) := max ⌈exp h⌉₊ (1 + rankN (rankR (α-1)))

theorem rank_min_size (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (positiveSupport p).card ≤ rankDim α h := by
  by_cases hn : smallEnd p
  · exact (smallEnd_support ha hp he hn).trans_le (le_max_left _ _)
  exact (rank_min_law ha hp he hm hn).1.trans (le_max_right _ _)

end Selection
