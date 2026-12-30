import StrongShortScale
import MaxMixture
import GaussianExtrema
import TwoLevelGaussian
import TwoLevelRestrictedGaussian
import BinaryLaw

/-! For order at least 24/17 the two-level reduction holds unconditionally.
The orbit statements include feasibility and retain all ties in the lists. -/
noncomputable section
namespace Selection

variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {α h : ℝ}

theorem gaussian_strong_max_shape (ha : 24/17 ≤ α) (hh : 0 < h) (hu : h < Real.log n)
    (hp : Law p) (he : entropy α p = h)
    (hm : IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (∀ i, 0 < p i) ∧ (positiveMasses p).card = 2 := by
  have hα : 1 < α := by linarith
  obtain ⟨v,hs,hf⟩ := max_solution hα hh hu hp he hm
  refine ⟨hf,?_⟩
  obtain ⟨k,l,hk,hn,x,y,hxy⟩ := massPattern_small hp (hs.two_strong ha)
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · have he' := hxy.emptyEntropy hp hα
    have heq : k = n := hxy.support_card.symm.trans (support_all_iff.mp hf)
    rw [he,heq] at he'
    exact (hu.ne he').elim
  exact (twoMasses_iff hp).mpr ⟨k,l,hk,hl,hn,x,y,hxy⟩

theorem gaussian_strong_min_list_iff (ha : 24/17 ≤ α) (hh : h ∈ Set.Icc 0 (Real.log n)) :
    IsMinOn gaussianWidth (twoList n α h) p ↔
      IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p := by
  have hα : 1 < α := by linarith
  obtain ⟨r,_,hr,er,_,_,hb⟩ := gaussianWidth_extrema hα hh
  have hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} r :=
    isMinOn_iff.mpr fun q hq => (hb q hq.1 hq.2).1
  exact gaussian_two_list_global_min hα ⟨r,hr,er,gaussian_strong_min_two ha hr er hm,hm⟩

theorem gaussian_strong_max_list_iff (ha : 24/17 ≤ α) (hh : 0 < h) (hu : h < Real.log n) :
    IsMaxOn gaussianWidth (fullList n α h) p ↔
      IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p := by
  have hα : 1 < α := by linarith
  obtain ⟨_,r,_,_,hr,er,hb⟩ := gaussianWidth_extrema (n := n) hα (h := h) ⟨hh.le,hu.le⟩
  have hm : IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} r :=
    isMaxOn_iff.mpr fun q hq => (hb q hq.1 hq.2).2
  exact gaussian_fullList_test hα hh
    ⟨r,hr,er,(gaussian_strong_max_shape ha hh hu hr er hm).2.le,hm⟩

theorem gaussian_strong_min_orbit_iff (ha : 24/17 ≤ α) (hh : h ∈ Set.Icc 0 (Real.log n)) :
    (Law p ∧ entropy α p = h ∧ IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) ↔
      ∃ q ∈ twoList n α h, IsMinOn gaussianWidth (twoList n α h) q ∧
        ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ := by
  constructor
  · rintro ⟨hp,he,hm⟩
    obtain ⟨q,hq,σ,eq⟩ := twoList_orbit (by linarith : 1 < α) hp he
      (gaussian_strong_min_two ha hp he hm)
    have hw := (congrArg gaussianWidth eq).trans (gaussianWidth_perm q σ)
    refine ⟨q,hq,(gaussian_strong_min_list_iff ha hh).mpr ?_,σ,eq⟩
    exact isMinOn_iff.mpr fun r hr => hw.symm.trans_le (isMinOn_iff.mp hm r hr)
  rintro ⟨q,hq,hm,σ,rfl⟩
  have hq' := (gaussian_strong_min_list_iff ha hh).mp hm
  exact ⟨law_permute hq.1 σ,(entropy_permute α q σ).trans hq.2.1,
    isMinOn_iff.mpr fun r hr => (gaussianWidth_perm q σ).trans_le (isMinOn_iff.mp hq' r hr)⟩

theorem gaussian_strong_max_orbit_iff (ha : 24/17 ≤ α) (hh : 0 < h) (hu : h < Real.log n) :
    (Law p ∧ entropy α p = h ∧ IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) ↔
      ∃ q ∈ fullList n α h, IsMaxOn gaussianWidth (fullList n α h) q ∧
        ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ := by
  constructor
  · rintro ⟨hp,he,hm⟩
    obtain ⟨q,hq,hq',hs⟩ := gaussian_max_two_orbit (by linarith : 1 < α) hh hp he hm
      (gaussian_strong_max_shape ha hh hu hp he hm).2.le
    exact ⟨q,hq,(gaussian_strong_max_list_iff ha hh hu).mpr hq',hs⟩
  rintro ⟨q,hq,hm,σ,rfl⟩
  have hq' := (gaussian_strong_max_list_iff ha hh hu).mp hm
  exact ⟨law_permute hq.1.1 σ,(entropy_permute α q σ).trans hq.1.2.1,
    isMaxOn_iff.mpr fun r hr => (isMaxOn_iff.mp hq' r hr).trans_eq (gaussianWidth_perm q σ).symm⟩

/-- At entropy at most log 2 and strictly inside the feasible interval,
the full maximizing set is one orbit with one large mass. -/
theorem gaussian_strong_low_Q (ha : 24/17 ≤ α) (hh : 0 < h) (hu : h < Real.log n)
    (hs : h ≤ Real.log 2) :
    ∃ Q ∈ fullList n α h, TwoPattern Q 1 (n-1) ∧
      IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} Q ∧
      ∀ p : Fin n → ℝ,
        (Law p ∧ entropy α p = h ∧ IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) ↔
          ∃ σ : Equiv.Perm (Fin n), p = Q ∘ σ := by
  have hα : 1 < α := by linarith
  obtain ⟨Q,hQ,hT,horb⟩ := gaussian_low_two_orbit hα hh hu hs
  have huniq := fullList_unique_low (NeZero.pos n) hα hh hu hs
  have hM : IsMaxOn gaussianWidth (fullList n α h) Q :=
    isMaxOn_iff.mpr fun r hr => le_of_eq (congrArg gaussianWidth (huniq.unique hr hQ))
  refine ⟨Q,hQ,hT,(gaussian_strong_max_list_iff ha hh hu).mp hM,?_⟩
  intro p
  constructor
  · rintro ⟨hp,he,hm⟩
    exact horb p hp he hm (gaussian_strong_max_shape ha hh hu hp he hm).2.le
  exact fun hσ => (gaussian_strong_max_orbit_iff ha hh hu).mpr ⟨Q,hQ,hM,hσ⟩

/-- A minimizing law has a unique pair of integer indices, including
the possible diagonal cell at the logarithm of an integer. -/
theorem gaussian_strong_min_index (ha : 24/17 ≤ α) (hp : Law p) (he : entropy α p = h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    ∃! b ∈ twoGrid n h, TwoPattern p b.1 (b.2-b.1) := by
  have hα : 1 < α := by linarith
  obtain ⟨q,hq,σ,eq⟩ := twoList_orbit hα hp he (gaussian_strong_min_two ha hp he hm)
  obtain ⟨b,⟨hb,ht⟩,hu⟩ := twoIndex_unique hα hq
  rw [eq]
  refine ⟨b,⟨mem_twoGrid.mpr hb,ht.perm σ⟩,?_⟩
  rintro c ⟨hc,ht'⟩
  refine hu c ⟨mem_twoGrid.mp hc,?_⟩
  have hs : (q ∘ σ) ∘ σ.symm = q := by ext i; simp
  exact hs ▸ ht'.perm σ.symm

/-- For a maximizing law the index reduces to the unique number of
large masses in the interval 1 through ceil(exp h) minus one. -/
theorem gaussian_strong_max_index (ha : 24/17 ≤ α) (hh : 0 < h) (hu : h < Real.log n)
    (hp : Law p) (he : entropy α p = h)
    (hm : IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    ∃! k ∈ Finset.Icc 1 (⌈Real.exp h⌉₊ - 1), TwoPattern p k (n-k) := by
  obtain ⟨q,hq,_,σ,eq⟩ := (gaussian_strong_max_orbit_iff ha hh hu).mp ⟨hp,he,hm⟩
  obtain ⟨k,⟨hk,ht⟩,hw⟩ := fullLabel_unique (NeZero.pos n) (by linarith : 1 < α) hq
  have heq : fullLabels n h = Finset.Icc 1 (⌈Real.exp h⌉₊ - 1) := by
    rw [fullLabels,if_neg hu.ne,if_pos hu,lowLabels_interval (NeZero.pos n) hu.le]
  rw [eq,← heq]
  refine ⟨k,⟨hk,ht.perm σ⟩,?_⟩
  rintro j ⟨hj,ht'⟩
  refine hw j ⟨hj,?_⟩
  have hs : (q ∘ σ) ∘ σ.symm = q := by ext i; simp
  exact hs ▸ ht'.perm σ.symm

end Selection
