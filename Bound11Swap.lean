import Bound11Span
import Sharp9Lower
import Full10Main

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

open SharpGap Finset

variable {n : ℕ} [NeZero n] {p v : Fin n → ℝ} {α h : ℝ} {i j k : Fin n}

theorem PriceSolution.bound11_min_split (hs : PriceSolution α h p v) (ha : 1 < α)
    (hk : 0 < p k) (hkj : p k < p j) (hji : p j ≤ p i) (hne : i ≠ j)
    (hm : IsLocalMinOn gaussianWidth (full10Face α h p) p) :
    divided (scorePower p v α) (v j) (v k) ≤ divided (scorePower p v α) (v i) (v j) := by
  obtain ⟨T,η,hf⟩ := hs.affine ha
  have hj := hk.trans hkj
  rw [hs.rank_slope ha hf hk hkj]
  rcases hji.eq_or_lt with he|hl
  · have hv := le_antisymm (hs.rank_le ha hj he.le) (hs.rank_le ha (hj.trans_eq he) he.ge)
    rw [divided,if_pos hv,hs.rank_deriv hj,div_le_iff₀ hf.mult,mul_comm _ T]
    exact hs.near_exchange ha hj hne.symm he hk hkj.ne.symm hm
      (fun l hl => (hf.price l (mem_positiveSupport.mp hl)).2.2)
  exact (hs.rank_slope ha hf hj hl).ge

theorem PriceSolution.bound11_max_split (hs : PriceSolution α h p v) (ha : 1 < α)
    (hk : 0 < p k) (hkj : p k ≤ p j) (hji : p j < p i) (hne : j ≠ k)
    (hm : IsLocalMaxOn gaussianWidth (full10Face α h p) p) :
    divided (scorePower p v α) (v j) (v k) ≤ divided (scorePower p v α) (v i) (v j) := by
  obtain ⟨T,η,hf⟩ := hs.affine ha
  have hj := hk.trans_le hkj
  rw [hs.rank_slope ha hf hj hji]
  rcases hkj.eq_or_lt with he|hl
  · have hv := le_antisymm (hs.rank_le ha hk he.le) (hs.rank_le ha hj he.ge)
    rw [divided,if_pos hv,hs.rank_deriv hk,le_div_iff₀ hf.mult,mul_comm _ T]
    exact gaussian_max_exchange hs ha hk hf hne.symm he (he.trans_lt hji) hm
  exact (hs.rank_slope ha hf hk hl).le

theorem bound11_reverse_min (ha : 1 < α) (ht : α < triadOrder) (hh : bound11Floor α ≤ h)
    (hp : Law p) (he : entropy α p = h) (hf : ∀ i, 0 < p i) (hn : (positiveSupport p).card = 3)
    (hm : IsLocalMinOn gaussianWidth (full10Face α h p) p) : rankUpper p := by
  obtain ⟨v,hs⟩ := full10_face_solution ha hp he (full10_local_stationary ha hp (Or.inl hm))
  obtain ⟨k,_,hk⟩ := exists_min_image univ p univ_nonempty
  by_contra hu
  obtain ⟨i,j,hkj,hji,hne,_⟩ := rank_upper_pair (fun l _ => hk l (mem_univ _)) hf hu
  have hr := sharp9_below hp hn (hf i) (hf j) (hf k) hne
    (fun h => hkj.ne (congrArg p h.symm)) (hs.rank_le ha (hf j) hji)
    (hs.ordered ha (hf k) hkj).le (hs.ordered ha (hf k) (hkj.trans_le hji))
    ha (hs.bound11_span ha ht hh hn (hf k) (hkj.trans_le hji))
  exact (not_lt_of_ge (hs.bound11_min_split ha (hf k) hkj hji hne hm)) (sub_neg.mp hr)

theorem bound11_reverse_max (ha : 1 < α) (ht : α < triadOrder) (hh : bound11Floor α ≤ h)
    (hp : Law p) (he : entropy α p = h) (hn : (positiveSupport p).card = 3)
    (hm : IsLocalMaxOn gaussianWidth (full10Face α h p) p) : smallEnd p := by
  obtain ⟨v,hs⟩ := full10_face_solution ha hp he (full10_local_stationary ha hp (Or.inr hm))
  obtain ⟨k,hk,hl⟩ := exists_min_image (positiveSupport p) p (card_pos.mp (support_pos hp))
  have hk' := mem_positiveSupport.mp hk
  by_contra hu
  obtain ⟨i,j,hj,hkj,hji,hne,_⟩ := rank_lower_pair hp (fun l h => hl l (mem_positiveSupport.mpr h)) hu
  have hr := sharp9_below hp hn (hj.trans hji) hj hk'
    (fun h => hji.ne (congrArg p h.symm)) hne (hs.ordered ha hj hji).le (hs.rank_le ha hk' hkj)
    (hs.ordered ha hk' (hkj.trans_lt hji)) ha (hs.bound11_span ha ht hh hn hk' (hkj.trans_lt hji))
  exact (not_lt_of_ge (hs.bound11_max_split ha hk' hkj hji hne hm)) (sub_neg.mp hr)
end Selection
