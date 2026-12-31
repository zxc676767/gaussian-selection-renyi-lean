import Slide11Secant

noncomputable section
open Real SharpGap Set Finset
namespace Selection
variable {n : ℕ} {p v : Fin n → ℝ} {α β h a T η : ℝ} {i j k : Fin n}

variable [NeZero n]

theorem slide11_rank_min (ha : 1.23 ≤ α) (hg : Slide11Span (-30000000) 30000000)
    (hp : Law p) (he : entropy α p = h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p)
    (hc : (positiveSupport p).card = 3 → ∃ γ, 1 < γ ∧ γ ≤ α ∧ RankThree γ) :
    smallEnd p := by
  have ha' : 1 < α := by linarith
  by_contra hn
  obtain ⟨v,hs⟩ := min_solution ha' hp he hm
  obtain ⟨k,hk,ht⟩ := exists_min_image (positiveSupport p) p (card_pos.mp (support_pos hp))
  have hk' := mem_positiveSupport.mp hk
  obtain ⟨i,j,hj,hkj,hji,hne,_⟩ :=
    rank_lower_pair hp (fun l h => ht l (mem_positiveSupport.mpr h)) hn
  have hl : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact isMinOn_iff.mp hm q ⟨hq.1,hq.2.1⟩
  have hki := hkj.trans_lt hji
  have hc' := slide11_rank_secant hp ha hg (hj.trans hji) hj hk'
    (fun h => hji.ne (congrArg p h.symm)) (fun h => hki.ne (congrArg p h.symm)) hne
    (hs.ordered ha' hj hji).le (hs.rank_le ha' hk' hkj) (hs.ordered ha' hk' hki)
    (fun l h => hs.rank_le ha' hk' (ht l (mem_positiveSupport.mpr h))) hc
  exact (sub_pos.mp hc').not_le (hs.rank_min_split ha' hk' hkj hji hne hl)

theorem slide11_rank_max (ha : 1.23 ≤ α) (hg : Slide11Span (-30000000) 30000000)
    (hc : n = 3 → ∃ γ, 1 < γ ∧ γ ≤ α ∧ RankThree γ)
    (hp : Law p)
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

  have hki := hkj.trans_le hji
  have ht'' := slide11_rank_secant hp ha hg (hf i) (hf j) (hf k) hne
    (fun h => hki.ne (congrArg p h.symm)) (fun h => hkj.ne (congrArg p h.symm))
    (hs.rank_le ha' (hf j) hji) (hs.ordered ha' (hf k) hkj).le (hs.ordered ha' (hf k) hki)
    (fun l _ => hs.rank_le ha' (hf k) (ht' l)) (fun h => hc (hsup.symm.trans h))
  exact (sub_pos.mp ht'').not_le hx

end Selection
