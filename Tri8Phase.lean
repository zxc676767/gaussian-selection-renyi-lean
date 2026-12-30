import Tri8Suffices
import Rank8Orbits

/-! The three-label test controls both extrema. Up to dimension three,
the four-label cutoff calculations are entirely unnecessary. -/
noncomputable section
open Real SharpGap Set Finset
namespace Selection
variable {n : ℕ} {p v : Fin n → ℝ} {α h : ℝ} {i j k : Fin n}

theorem tri8_card_secant (hp : Law p) (hN : n ≤ 3) (ha : triadOrder ≤ α)
    (hc : Tri8Box triadOrder)
    (hi : 0 < p i) (hj : 0 < p j) (hk : 0 < p k)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h1 : v j ≤ v i) (h2 : v k ≤ v j) (h3 : v k < v i) :
    0 < divided (scorePower p v α) (v i) (v j) - divided (scorePower p v α) (v j) (v k) := by
  have hsub : ({i,j,k} : Finset (Fin n)) ⊆ positiveSupport p := by
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact mem_positiveSupport.mpr hi
    · exact mem_positiveSupport.mpr hj
    exact mem_positiveSupport.mpr hk
  have hn : (positiveSupport p).card = 3 := by
    have hle : (positiveSupport p).card ≤ n := by simpa using (positiveSupport p).card_le_univ
    have hge := Finset.card_le_card hsub
    simp [hij,hik,hjk] at hge
    omega
  exact scorePower_secant_transfer hp v h1 h2 (by linarith only [triad_interval.1] :
    1 < triadOrder) ha (hc.secant (by linarith only [triad_interval.1]) hp hn
      hi hj hk hij hik hjk h1 h2 h3)

theorem tri8_threshold_entry (ha : triadOrder ≤ α) (hc : Tri8Box triadOrder) :
    ∃ γ, 1 < γ ∧ γ ≤ α ∧ RankThree γ :=
  ⟨triadOrder,by linarith only [triad_interval.1],ha,tri8_rank_exact hc⟩

variable [NeZero n]

theorem tri8_phase_min (ha : triadOrder ≤ α) (hc : Tri8Box triadOrder)
    (hgrid : n ≤ 3 ∨ RankGrid) (hp : Law p) (he : entropy α p = h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    smallEnd p := by
  have ha' : 1 < α := by linarith only [ha,triad_interval.1]
  rcases hgrid with hN|hg
  swap
  · exact rank_grid_min (by linarith only [ha,triad_interval.1]) hg hp he hm
      (fun _ => tri8_threshold_entry ha hc)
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
  have hc' := tri8_card_secant hp hN ha hc (hj.trans hji) hj hk'
    (fun h => hji.ne (congrArg p h.symm)) (fun h => hki.ne (congrArg p h.symm)) hne
    (hs.ordered ha' hj hji).le (hs.rank_le ha' hk' hkj) (hs.ordered ha' hk' hki)
  exact (sub_pos.mp hc').not_le (hs.rank_min_split ha' hk' hkj hji hne hl)

theorem tri8_phase_max (ha : triadOrder ≤ α) (hc : Tri8Box triadOrder)
    (hgrid : n ≤ 3 ∨ RankGrid) (hp : Law p) (hh : 0 < h) (he : entropy α p = h)
    (hm : IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    rankUpper p := by
  have ha' : 1 < α := by linarith only [ha,triad_interval.1]
  rcases hgrid with hN|hg
  swap
  · exact rank_grid_max (by linarith only [ha,triad_interval.1]) hg
      (fun _ => tri8_threshold_entry ha hc) hp hh he hm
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
  have ht'' := tri8_card_secant hp hN ha hc (hf i) (hf j) (hf k) hne
    (fun h => hki.ne (congrArg p h.symm)) (fun h => hkj.ne (congrArg p h.symm))
    (hs.rank_le ha' (hf j) hji) (hs.ordered ha' (hf k) hkj).le (hs.ordered ha' (hf k) hki)
  exact (sub_pos.mp ht'').not_le hx

end Selection
