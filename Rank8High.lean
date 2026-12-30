import Rank8Global
import RepeatSlope
import ImprovedList

noncomputable section
open Real SharpGap Set Finset
namespace Selection
variable {n : ℕ} {p v : Fin n → ℝ} {α β h a T η : ℝ} {i j k : Fin n}

variable [NeZero n]

theorem rank_upper_strong (ha : 24/17 ≤ α) (hp : Law p) (hh : 0 < h) (he : entropy α p = h)
    (hm : IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) : rankUpper p := by
  have ha' : 1 < α := by linarith
  by_contra hn
  obtain ⟨_,_,_,v,hs,_⟩ := rank_max_law ha' hh hp he hm hn
  have hu : h < log n := by
    refine lt_of_le_of_ne (he.symm.trans_le (entropy_le_log hp ha')) ?_
    intro ht
    have heq := (entropy_eq_log_iff hp ha').mp (he.trans ht)
    exact hn ⟨rank_two_labels (y := (n:ℝ)⁻¹) (fun i _ => Or.inl (heq i)),
      fun i j hij => (hij.ne ((heq i).trans (heq j).symm)).elim⟩
  obtain ⟨hf,h2⟩ := gaussian_strong_max_shape ha hh hu hp he hm
  apply hn
  refine ⟨h2.le,?_⟩
  rintro i j hij ⟨a,b,hab,ha1,hb1⟩
  obtain ⟨T,η,ht⟩ := hs.affine ha'
  have hl : IsLocalMaxOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact isMaxOn_iff.mp hm q ⟨hq.1,hq.2.1⟩
  have hia := hij.trans_eq ha1.symm
  have hx := gaussian_top_exchange hs ha' (hf a) ht hab (ha1.trans hb1.symm) (hf i) hia hl
  exact (hs.endpoint_slopes ha (hf i) hia ht.mult
    (fun l h => (ht.price l (mem_positiveSupport.mp h)).2.2)).2.not_le hx

theorem rank_upper_many (ha : 123/100 ≤ α) (hN : 737854 ≤ n) (hp : Law p)
    (hh : 0 < h) (he : entropy α p = h)
    (hm : IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) : rankUpper p := by
  have ha' : 1 < α := by linarith
  by_contra hn
  obtain ⟨hsup,_,_,v,hs,_⟩ := rank_max_law ha' hh hp he hm hn
  have hf := support_all_iff.mpr hsup
  obtain ⟨k,_,ht⟩ := exists_min_image univ p univ_nonempty
  have ht' (l) := ht l (mem_univ _)
  obtain ⟨i,j,hkj,hji,hne,_⟩ := rank_upper_pair (fun l _ => ht' l) hf hn
  have hl : IsLocalMaxOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact isMaxOn_iff.mp hm q ⟨hq.1,hq.2.1⟩
  have hx := hs.rank_max_split ha' (hf k) hkj hji hne hl
  have hg := compact_many_secant hp (hN.trans_eq hsup.symm) (hf i) (hf j) hne
    (hs.rank_le ha' (hf j) hji) (hs.ordered ha' (hf k) hkj).le
    (hs.ordered ha' (hf k) (hkj.trans_le hji)) (fun l _ => hs.rank_le ha' (hf k) (ht' l))
    (β := α-1) (by linarith)
  exact (sub_pos.mp hg).not_le hx

end Selection
