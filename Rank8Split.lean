import TopExchange
import CompactSmall
import NearOrbit

/-! The two possible collapsed slopes on a support face. -/
noncomputable section
open Real SharpGap Set Finset
namespace Selection
variable {n : ℕ} {p v : Fin n → ℝ} {α β h a T η : ℝ} {i j k : Fin n}

theorem PriceSolution.rank_slope (hs : PriceSolution α h p v) (ha : 1 < α)
    (hf : AffinePricing (gaussianJ p v) p v (α-1) T η)
    (hi : 0 < p i) (hij : p i < p j) :
    divided (scorePower p v α) (v j) (v i) = 1/T := by
  have hj := hi.trans hij
  have horder := hs.ordered ha hi hij
  rw [divided,if_neg horder.ne,scorePower,scorePower,← hs.mass i hi,← hs.mass j hj,
    div_eq_div_iff (sub_pos.mpr horder).ne' hf.mult.ne',
    (hf.price i hi).2.2,(hf.price j hj).2.2]
  ring

theorem PriceSolution.rank_deriv (hs : PriceSolution α h p v) (hi : 0 < p i) :
    deriv (scorePower p v α) (v i) =
      (α-1)*(p i)^(α-1-1) * deriv (gaussianJ p v) (v i) := by
  have hd : HasDerivAt (scorePower p v α)
      ((α-1)*(p i)^(α-1-1) * deriv (gaussianJ p v) (v i)) (v i) := by
    rw [hs.mass i hi, mul_comm _ (deriv _ _), ← mul_assoc]
    exact (gaussianJ_differentiable hs.law v (v i)).hasDerivAt.rpow_const
      (Or.inl (gaussianJ_pos hs.law v (v i)).ne')
  exact hd.deriv

theorem PriceSolution.rank_le (hs : PriceSolution α h p v) (ha : 1 < α)
    (hi : 0 < p i) (hij : p i ≤ p j) : v i ≤ v j := by
  rcases hij.eq_or_lt with h|h
  · obtain ⟨_,_,_,hc⟩ := hs.price
    rw [(hc i hi).2,(hc j (hi.trans_eq h)).2,h]
  exact (hs.ordered ha hi h).le

variable [NeZero n]

theorem PriceSolution.rank_max_split (hs : PriceSolution α h p v) (ha : 1 < α)
    (hk : 0 < p k) (hkj : p k < p j) (hji : p j ≤ p i) (hne : i ≠ j)
    (hm : IsLocalMaxOn gaussianWidth
       {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p) :
    divided (scorePower p v α) (v i) (v j) ≤ divided (scorePower p v α) (v j) (v k) := by
  obtain ⟨T,η,hf⟩ := hs.affine ha
  have hj := hk.trans hkj
  rw [hs.rank_slope ha hf hk hkj]
  rcases hji.eq_or_lt with he|hl
  · have hv := le_antisymm (hs.rank_le ha hj he.le) (hs.rank_le ha (hj.trans_eq he) he.ge)
    rw [divided,if_pos hv,hs.rank_deriv hj,le_div_iff₀ hf.mult,mul_comm _ T]
    exact gaussian_top_exchange hs ha hj hf hne.symm he hk hkj hm
  exact (hs.rank_slope ha hf hj hl).le

theorem PriceSolution.rank_min_split (hs : PriceSolution α h p v) (ha : 1 < α)
    (hk : 0 < p k) (hkj : p k ≤ p j) (hji : p j < p i) (hne : j ≠ k)
    (hm : IsLocalMinOn gaussianWidth
       {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p) :
    divided (scorePower p v α) (v i) (v j) ≤ divided (scorePower p v α) (v j) (v k) := by
  obtain ⟨T,η,hf⟩ := hs.affine ha
  have hj := hk.trans_le hkj
  rw [hs.rank_slope ha hf hj hji]
  rcases hkj.eq_or_lt with he|hl
  · have hv := le_antisymm (hs.rank_le ha hk he.le) (hs.rank_le ha hj he.ge)
    rw [divided,if_pos hv,hs.rank_deriv hk,div_le_iff₀ hf.mult,mul_comm _ T]
    exact hs.repeated_min ha hk hne.symm he (he.trans_lt hji) hm
      (fun l hl => (hf.price l (mem_positiveSupport.mp hl)).2.2)
  exact (hs.rank_slope ha hf hk hl).ge

end Selection
