import Orbit11Global

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} [NeZero n] {α h : ℝ} {p : Fin n → ℝ}

theorem orbit11_lower_reduced_iff (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) :
    IsMinOn gaussianWidth (orbit11Lower n α h) p ↔
      IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p := by
  constructor
  · intro hm
    obtain ⟨r,_,hu,he,_,_,hb⟩ := gaussianWidth_extrema ha hh
    have hu' : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} r :=
      isMinOn_iff.mpr fun q hq => (hb q hq.1 hq.2).1
    obtain ⟨q,hq,σ,eq⟩ := orbit11_lower_cover ha hu he hu'
    have hw := (congrArg gaussianWidth eq).trans (gaussianWidth_perm q σ)
    refine isMinOn_iff.mpr fun s hs => ?_
    exact (isMinOn_iff.mp hm q hq).trans (hw.symm.trans_le (isMinOn_iff.mp hu' s hs))
  intro hm
  exact isMinOn_iff.mpr fun q hq => isMinOn_iff.mp hm q (orbit11_list_feasible ha hq.1)

theorem orbit11_upper_reduced_iff (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) :
    IsMaxOn gaussianWidth (orbit11Upper n α h) p ↔
      IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p := by
  constructor
  · intro hm
    obtain ⟨_,r,_,_,hu,he,hb⟩ := gaussianWidth_extrema ha hh
    have hu' : IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} r :=
      isMaxOn_iff.mpr fun q hq => (hb q hq.1 hq.2).2
    obtain ⟨q,hq,σ,eq⟩ := orbit11_upper_cover ha hu he hu'
    have hw := (congrArg gaussianWidth eq).trans (gaussianWidth_perm q σ)
    refine isMaxOn_iff.mpr fun s hs => ?_
    exact ((isMaxOn_iff.mp hu' s hs).trans_eq hw).trans (isMaxOn_iff.mp hm q hq)
  intro hm
  exact isMaxOn_iff.mpr fun q hq => isMaxOn_iff.mp hm q (orbit11_list_feasible ha hq.1)

theorem orbit11_min_iff (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) :
    (Law p ∧ entropy α p = h ∧ IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) ↔
      ∃ q ∈ orbit11Lower n α h, IsMinOn gaussianWidth (orbit11Lower n α h) q ∧
        ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ := by
  constructor
  · rintro ⟨hp,he,hm⟩
    obtain ⟨q,hq,σ,eq⟩ := orbit11_lower_cover ha hp he hm
    have hw := (congrArg gaussianWidth eq).trans (gaussianWidth_perm q σ)
    refine ⟨q,hq,(orbit11_lower_reduced_iff ha hh).mpr ?_,σ,eq⟩
    exact isMinOn_iff.mpr fun r h => hw.symm.trans_le (isMinOn_iff.mp hm r h)
  rintro ⟨q,hq,hm,σ,rfl⟩
  have hq' := (orbit11_lower_reduced_iff ha hh).mp hm
  obtain ⟨hl,he⟩ := orbit11_list_feasible ha hq.1
  refine ⟨law_permute hl σ,(entropy_permute α q σ).trans he,?_⟩
  exact isMinOn_iff.mpr fun r h => (gaussianWidth_perm q σ).trans_le (isMinOn_iff.mp hq' r h)

theorem orbit11_max_iff (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) :
    (Law p ∧ entropy α p = h ∧ IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) ↔
      ∃ q ∈ orbit11Upper n α h, IsMaxOn gaussianWidth (orbit11Upper n α h) q ∧
        ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ := by
  constructor
  · rintro ⟨hp,he,hm⟩
    obtain ⟨q,hq,σ,eq⟩ := orbit11_upper_cover ha hp he hm
    have hw := (congrArg gaussianWidth eq).trans (gaussianWidth_perm q σ)
    refine ⟨q,hq,(orbit11_upper_reduced_iff ha hh).mpr ?_,σ,eq⟩
    exact isMaxOn_iff.mpr fun r h => (isMaxOn_iff.mp hm r h).trans_eq hw
  rintro ⟨q,hq,hm,σ,rfl⟩
  have hq' := (orbit11_upper_reduced_iff ha hh).mp hm
  obtain ⟨hl,he⟩ := orbit11_list_feasible ha hq.1
  refine ⟨law_permute hl σ,(entropy_permute α q σ).trans he,?_⟩
  exact isMaxOn_iff.mpr fun r h => (isMaxOn_iff.mp hq' r h).trans_eq (gaussianWidth_perm q σ).symm

end Selection
