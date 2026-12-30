import CompactFinish
import RepeatMinimum

/-! At the smaller mass the degenerate secant is the exact
test needed to rule out repeated coordinates. -/
noncomputable section
open Real SharpGap Set
namespace Selection
variable {n : ℕ} {p c : Fin n → ℝ} {α h T η : ℝ} {i k : Fin n}

theorem PriceSolution.compact_small_slope (hs : PriceSolution α h p c)
    (ha : 123/100 ≤ α) (hN : 737854 ≤ (positiveSupport p).card)
    (hi : 0 < p i) (hk : p i < p k) (hT : 0 < T)
    (hc : ∀ l ∈ positiveSupport p, c l = η + T*(p l)^(α-1)) :
    T*((α-1)*(p i)^(α-1-1) * deriv (gaussianJ p c) (c i)) < 1 := by
  have hα : 1 < α := by linarith
  have hpk := hi.trans hk
  have horder := hs.ordered hα hi hk
  have hmin (l : Fin n) (hl : 0 < p l) : c i ≤ c l := by
    obtain ⟨_,_,_,_,u,v,ht⟩ := massPattern_small hs.law (hs.two_of_many_labels ha hN)
    have hku : p k ≤ u := by
      rcases ht.2.2.2.2 k with h|h|h
      · exact h.le
      · exact h.trans_le ht.2.1.le
      exact h.trans_le ht.px.le
    have hiv : p i = v :=
      ((ht.2.2.2.2 i).resolve_left (hk.trans_le hku).ne).resolve_right hi.ne'
    rcases ht.2.2.2.2 l with h|h|h
    · exact (hs.ordered hα hi ((hiv.trans_lt ht.2.1).trans_eq h.symm)).le
    · rw [hc i (mem_positiveSupport.mpr hi),hc l (mem_positiveSupport.mpr hl),hiv,h]
    exact (hl.ne' h).elim
  have hd : HasDerivAt (scorePower p c α)
      ((α-1)*(p i)^(α-1-1) * deriv (gaussianJ p c) (c i)) (c i) := by
    rw [hs.mass i hi, mul_comm _ (deriv _ _), ← mul_assoc]
    exact (gaussianJ_differentiable hs.law c (c i)).hasDerivAt.rpow_const
      (Or.inl (gaussianJ_pos hs.law c (c i)).ne')
  have he : slope (scorePower p c α) (c i) (c k) = 1 / T := by
    rw [slope_def_field, scorePower, scorePower, ← hs.mass i hi, ← hs.mass k hpk,
      div_eq_div_iff (sub_pos.mpr horder).ne' hT.ne',
      hc i (mem_positiveSupport.mpr hi), hc k (mem_positiveSupport.mpr hpk)]
    ring
  have hne : k ≠ i := by intro h; subst k;exact lt_irrefl _ hk
  have hs' := compact_many_secant hs.law hN hpk hi hne horder.le le_rfl horder hmin
    (show 23/100 ≤ α-1 by linarith)
  change 0 < divided (scorePower p c α) (c k) (c i) -
    divided (scorePower p c α) (c i) (c i) at hs'
  rw [divided,if_neg horder.ne,divided,if_pos rfl,sub_pos,hd.deriv] at hs'
  rw [slope_def_field] at he
  rw [he,lt_div_iff₀ hT,mul_comm _ T] at hs'
  exact hs'

variable [NeZero n]
theorem gaussian_compact_min_shape (ha : 123/100 ≤ α) (hN : 737854 ≤ ⌈exp h⌉₊)
    (hp : Law p) (he : entropy α p = h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) : smallEnd p := by
  have hα : 1 < α := by linarith
  obtain ⟨v,hs⟩ := min_solution hα hp he hm
  obtain ⟨T,η,hT,hc⟩ := hs.price
  have he' := fun l (hl : l ∈ positiveSupport p) => (hc l (mem_positiveSupport.mp hl)).2
  have hb := entropy_support_lower_bound hp hα
  rw [he] at hb
  apply smallEnd_of_no_repeat hp (hs.two_of_many_labels ha (hN.trans hb))
  intro i j k hi hij hji hk
  have hlocal : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact isMinOn_iff.mp hm q ⟨hq.1,hq.2.1⟩
  exact (not_le_of_gt (hs.compact_small_slope ha (hN.trans hb) hi hk hT he'))
    (hs.repeated_min hα hi hij hji hk hlocal he')

end Selection
