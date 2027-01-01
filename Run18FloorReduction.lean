import Run18FloorTransfer
import Run18FloorNecessary
import Run18FloorHalf

noncomputable section
open Real Set Finset
namespace Selection

theorem floor18_reduction {w b h : ℝ} (hw : floor18Z ≤ w) (hb : 0 < b)
    (hu : b ≤ 1/4) (hh : w ≤ 2*b*h) (he : Floor18Bad b h) :
    ∃ S x : ℝ, 0 < S ∧ 0 < x ∧ w ≤ b*(S+3)^2 ∧ x ≤ S+13 ∧
      b*S*x-b*x^2/2 ≤ log (1+b*S*x) := by
  obtain ⟨r,hr',q,i,c,hr,hq,ht,hc⟩ := floor18_transfer hb he
  letI : NeZero r := hr'
  have ha : 1 < 1+b := by linarith only [hb]
  obtain ⟨v,hs⟩ := min_solution ha hq.1 hq.2.1 hq.2.2
  have hp := floor18_half ht hq.2.1 hb hu (hw.trans hh)
  have hm : 1 < (Finset.univ.erase i).card := by
    rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin];omega
  obtain ⟨j,hj,k,hk,hjk⟩ := Finset.one_lt_card.mp hm
  have hj' := (mem_erase.mp hj).1
  have hjc := ht.flat j hj'
  have hkc := ht.flat k (mem_erase.mp hk).1
  have hd := hjc.trans_lt hc
  have hl : IsLocalMinOn gaussianWidth
      {t | Law t ∧ entropy (1+b) t = h ∧ positiveSupport t = positiveSupport q} q := by
    filter_upwards [self_mem_nhdsWithin] with t ht'
    exact isMinOn_iff.mp hq.2.2 t ⟨ht'.1,ht'.2.1⟩
  refine ⟨gaussianM q v (-v j),v i-v j,gaussianM_pos ht.law v _,
    sub_pos.mpr (hs.ordered ha (ht.pos j) hd),?_,hs.floor18_span ha ht hr hj' hc.le hp,
    hs.floor18_necessary hb (ht.pos k) (hkc.trans hjc.symm) hd hjk hl⟩
  have hl' := hs.floor18_labels ha ht hj' hc.le
  have hn := hq.2.1.symm.trans_le (entropy_le_log hq.1 ha)
  have hK := pow_le_pow_left₀ (barrier18_K_pos (show 1 < r by omega)).le hl' 2
  rw [barrier18K,sq_sqrt (by
    have hd' : 0 ≤ log (r:ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ r by omega))
    positivity)] at hK
  linarith only [hh,mul_le_mul_of_nonneg_left hn hb.le,mul_le_mul_of_nonneg_left hK hb.le]

end Selection
