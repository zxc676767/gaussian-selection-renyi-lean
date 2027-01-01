import Run18RaySlope

/-! In every dimension at least three a single test law gives
a strictly positive interval on which it fails. Its masses and
prices are fixed once at order two. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} [NeZero n] {a : ℝ} {p v : Fin n → ℝ}

theorem ray18_local (ho : Orbit11Opt true a (entropy a p) p) :
    IsLocalMaxOn gaussianWidth (full10Face a (entropy a p) p) p := by
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact isMaxOn_iff.mp ho.2.2 q ⟨hq.1,hq.2.1⟩

omit [NeZero n] in
theorem ray18_labels (hn : 2 < n) (ht : TwoPattern p 1 (n-1)) :
    ∃ i j k, 0 < p j ∧ p j < p i ∧ p k = p j ∧ j ≠ k ∧
      ∀ l, 0 < p l → p l = p i ∨ p l = p j := by
  obtain ⟨x,y,T⟩ := ht
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp T.2.2.1
  have hi' : p i = x := mem_massClass.mp (by rw [hi];exact Finset.mem_singleton_self _)
  have hs : 1 < (massClass p y).card := by rw [T.2.2.2.1];omega
  obtain ⟨j,hj,k,hk,hne⟩ := Finset.one_lt_card.mp hs
  have he := mem_massClass.mp hj
  refine ⟨i,j,k,T.1.trans_eq he.symm,he.trans_lt (T.2.1.trans_eq hi'.symm),
    (mem_massClass.mp hk).trans he.symm,hne,?_⟩
  intro l hl
  rw [hi',he]
  exact (T.2.2.2.2 l).imp_right fun h => h.resolve_right hl.ne'

theorem ray18_fixed (hn : 2 < n) (ht : TwoPattern p 1 (n-1))
    (hs : PriceSolution 2 (entropy 2 p) p v) :
    ∃ d : ℝ, 0 < d ∧ ∀ a : ℝ, 1 < a →
      IsLocalMaxOn gaussianWidth (full10Face a (entropy a p) p) p → d ≤ a-1 := by
  obtain ⟨i,j,k,hj,hji,hk,hne,hfull⟩ := ray18_labels hn ht
  let L := log (p i)-log (p j)
  let D := deriv (gaussianJ p v) (v j)/p j*(v i-v j)
  have hL : 0 < L := sub_pos.mpr (log_lt_log hj hji)
  have hD : L < D := ray18_tangent hs (by norm_num) hj hji
  refine ⟨(D-L)/(D*L),div_pos (sub_pos.mpr hD) (mul_pos (hL.trans hD) hL),?_⟩
  intro a ha hm
  have hv := ray18_price hs (by norm_num) ha hj hji hfull
  exact ray18_gap (sub_pos.mpr ha) hL hD (ray18_slope hv ha hj hji hk hne hm)

end Selection
