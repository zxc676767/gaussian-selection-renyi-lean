import Run18DilationResult
import DualCdf

/-! A designated leader and a common offset on every other active label. -/
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
namespace Selection


variable {n m l : ℕ} {p q c v : Fin n → ℝ} {i j k : Fin n} {a h x y : ℝ}

structure Offer18Price (p c : Fin n → ℝ) (m : ℕ) (i : Fin n) (x : ℝ) : Prop where
  pos : 0 < p i
  size : (positiveSupport p).card = 1+m
  head : c i = 0
  other : ∀ k, k ≠ i → 0 < p k → c k = -x

theorem Offer18Price.product (H : Offer18Price p c m i x) (t : ℝ) :
    gaussianK p c t = gaussianPhi t * (gaussianPhi (t+x))^m := by
  rw [gaussianK,← Finset.mul_prod_erase _ _ (mem_positiveSupport.mpr H.pos),H.head,sub_zero]
  congr 1
  have hc : ((positiveSupport p).erase i).card = m := by
    rw [Finset.card_erase_of_mem (mem_positiveSupport.mpr H.pos),H.size]
    omega
  calc
    _ = ∏ _k ∈ (positiveSupport p).erase i, gaussianPhi (t+x) := by
      apply Finset.prod_congr rfl
      intro k hk
      obtain ⟨hne,hk⟩ := Finset.mem_erase.mp hk
      rw [H.other k hne (mem_positiveSupport.mp hk),sub_neg_eq_add]
    _ = _ := by rw [Finset.prod_const,hc]

theorem Offer18Price.sum (H : Offer18Price p c m i x) (hp : Law p) :
    ∑ k, p k * c k = -(x*(1-p i)) := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),H.head,mul_zero,add_zero]
  have hs : ∑ k ∈ Finset.univ.erase i, p k = 1-p i := by
    rw [eq_sub_iff_add_eq,Finset.sum_erase_add _ _ (Finset.mem_univ i),hp.2]
  rw [← hs,Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rcases (hp.1 k).eq_or_lt with he|he
  · rw [← he,zero_mul,mul_zero,neg_zero]
  rw [H.other k (Finset.mem_erase.mp hk).1 he]
  ring

end Selection
