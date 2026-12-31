import Orbit11Table
import Orbit11Bijection
import Orbit11Reduced

/-! The reduced scalar comparison for both sides.
Uniqueness identifies the row and parameter within each orbit.
Different orbits may attain the same value. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

namespace Orbit11Index
variable {n : ℕ} [NeZero n] {α h : ℝ} {p : Fin n → ℝ} (I : Orbit11Index n)

theorem min_cover (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    ∃ I : Orbit11Index n, I.minTable α h ∧ ∃ σ : Equiv.Perm (Fin n), p = I.law α h ∘ σ := by
  obtain ⟨q,hq,σ,eq⟩ := orbit11_lower_cover ha hp he hm
  obtain ⟨J,hJ,rfl⟩ := (list_iff ha).mp hq.1
  exact ⟨J,J.min_table ha hJ hq,σ,eq⟩

theorem min_compare (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) (hI : I.minTable α h) :
    IsMinOn (cost α h) {J | J.minTable α h} I ↔
      IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} (I.law α h) := by
  constructor
  · intro hm
    obtain ⟨r,_,hu,he,_,_,hb⟩ := gaussianWidth_extrema ha hh
    have hu' : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} r :=
      isMinOn_iff.mpr fun q hq => (hb q hq.1 hq.2).1
    obtain ⟨J,hJ,σ,eq⟩ := min_cover ha hu he hu'
    have hw := (congrArg gaussianWidth eq).trans (gaussianWidth_perm _ σ)
    have hc := isMinOn_iff.mp hm J hJ
    rw [← I.value ha hI.1,← J.value ha hJ.1] at hc
    refine isMinOn_iff.mpr fun s hs => ?_
    exact hc.trans (hw.symm.trans_le (isMinOn_iff.mp hu' s hs))
  intro hm
  refine isMinOn_iff.mpr fun J hJ => ?_
  have hj : J.minTable α h := hJ
  rw [← I.value ha hI.1,← J.value ha hj.1]
  exact isMinOn_iff.mp hm _ (orbit11_list_feasible ha (J.vector_mem ha hj.1))

theorem min_winner (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) :
    (Law p ∧ entropy α p = h ∧ IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) ↔
      ∃! I : Orbit11Index n, I.minTable α h ∧
        IsMinOn (cost α h) {J | J.minTable α h} I ∧
        ∃ σ : Equiv.Perm (Fin n), p = I.law α h ∘ σ := by
  constructor
  · rintro ⟨hp,he,hm⟩
    obtain ⟨J,hJ,σ,eq⟩ := min_cover ha hp he hm
    have hw := (congrArg gaussianWidth eq).trans (gaussianWidth_perm _ σ)
    refine ⟨J,⟨hJ,(J.min_compare ha hh hJ).mpr ?_,σ,eq⟩,?_⟩
    · exact isMinOn_iff.mpr fun r h => hw.symm.trans_le (isMinOn_iff.mp hm r h)
    rintro K ⟨hK,_,τ,eq'⟩
    exact K.unique J ha hK.1 hJ.1 τ σ eq' eq
  rintro ⟨J,⟨hJ,hm,σ,rfl⟩,_⟩
  obtain ⟨hl,he,_⟩ := J.feasible ha hJ.1
  have hq := (J.min_compare ha hh hJ).mp hm
  refine ⟨law_permute hl σ,(entropy_permute α _ σ).trans he,?_⟩
  exact isMinOn_iff.mpr fun r h => (gaussianWidth_perm _ σ).trans_le (isMinOn_iff.mp hq r h)

theorem max_cover (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hm : IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    ∃ I : Orbit11Index n, I.maxTable α h ∧ ∃ σ : Equiv.Perm (Fin n), p = I.law α h ∘ σ := by
  obtain ⟨q,hq,σ,eq⟩ := orbit11_upper_cover ha hp he hm
  obtain ⟨J,hJ,rfl⟩ := (list_iff ha).mp hq.1
  exact ⟨J,J.max_table ha hJ hq,σ,eq⟩

theorem max_compare (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) (hI : I.maxTable α h) :
    IsMaxOn (cost α h) {J | J.maxTable α h} I ↔
      IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} (I.law α h) := by
  constructor
  · intro hm
    obtain ⟨_,r,_,_,hu,he,hb⟩ := gaussianWidth_extrema ha hh
    have hu' : IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} r :=
      isMaxOn_iff.mpr fun q hq => (hb q hq.1 hq.2).2
    obtain ⟨J,hJ,σ,eq⟩ := max_cover ha hu he hu'
    have hw := (congrArg gaussianWidth eq).trans (gaussianWidth_perm _ σ)
    have hc := isMaxOn_iff.mp hm J hJ
    rw [← I.value ha hI.1,← J.value ha hJ.1] at hc
    refine isMaxOn_iff.mpr fun s hs => ?_
    exact ((isMaxOn_iff.mp hu' s hs).trans_eq hw).trans hc
  intro hm
  refine isMaxOn_iff.mpr fun J hJ => ?_
  have hj : J.maxTable α h := hJ
  rw [← I.value ha hI.1,← J.value ha hj.1]
  exact isMaxOn_iff.mp hm _ (orbit11_list_feasible ha (J.vector_mem ha hj.1))

theorem max_winner (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) :
    (Law p ∧ entropy α p = h ∧ IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) ↔
      ∃! I : Orbit11Index n, I.maxTable α h ∧
        IsMaxOn (cost α h) {J | J.maxTable α h} I ∧
        ∃ σ : Equiv.Perm (Fin n), p = I.law α h ∘ σ := by
  constructor
  · rintro ⟨hp,he,hm⟩
    obtain ⟨J,hJ,σ,eq⟩ := max_cover ha hp he hm
    have hw := (congrArg gaussianWidth eq).trans (gaussianWidth_perm _ σ)
    refine ⟨J,⟨hJ,(J.max_compare ha hh hJ).mpr ?_,σ,eq⟩,?_⟩
    · exact isMaxOn_iff.mpr fun r h => (isMaxOn_iff.mp hm r h).trans_eq hw
    rintro K ⟨hK,_,τ,eq'⟩
    exact K.unique J ha hK.1 hJ.1 τ σ eq' eq
  rintro ⟨J,⟨hJ,hm,σ,rfl⟩,_⟩
  obtain ⟨hl,he,_⟩ := J.feasible ha hJ.1
  have hq := (J.max_compare ha hh hJ).mp hm
  refine ⟨law_permute hl σ,(entropy_permute α _ σ).trans he,?_⟩
  exact isMaxOn_iff.mpr fun r h => (isMaxOn_iff.mp hq r h).trans_eq (gaussianWidth_perm _ σ).symm

end Orbit11Index

end Selection
