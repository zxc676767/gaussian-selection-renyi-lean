import Orbit11Index
import Orbit11Reduced

/-! The exact scalar comparison, including every tied optimizer. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

namespace Orbit11Index
variable {n : ℕ} [NeZero n] {α h : ℝ} {p : Fin n → ℝ} (I : Orbit11Index n)

theorem min_cost_iff (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) (hI : I.allowed false α h) :
    IsMinOn (cost α h) {J | J.allowed false α h} I ↔
      IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} (I.law α h) := by
  constructor
  · intro hm
    apply (orbit11_lower_reduced_iff ha hh).mp
    refine isMinOn_iff.mpr fun q hq => ?_
    obtain ⟨J,hJ,rfl⟩ := (list_iff ha).mp hq.1
    rw [I.value ha hI,J.value ha hJ]
    exact isMinOn_iff.mp hm J hJ
  intro hm
  refine isMinOn_iff.mpr fun J hJ => ?_
  have hj : J.allowed false α h := hJ
  rw [← I.value ha hI,← J.value ha hj]
  exact isMinOn_iff.mp hm _ (orbit11_list_feasible ha (J.vector_mem ha hj))

theorem min_orbit_iff (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) :
    (Law p ∧ entropy α p = h ∧ IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) ↔
      ∃ I : Orbit11Index n, I.allowed false α h ∧
        IsMinOn (cost α h) {J | J.allowed false α h} I ∧
        ∃ σ : Equiv.Perm (Fin n), p = I.law α h ∘ σ := by
  constructor
  · intro hm
    obtain ⟨q,hq,hq',σ,eq⟩ := (orbit11_min_iff ha hh).mp hm
    obtain ⟨J,hJ,rfl⟩ := (list_iff ha).mp hq.1
    exact ⟨J,hJ,(J.min_cost_iff ha hh hJ).mpr
      ((orbit11_lower_reduced_iff ha hh).mp hq'),σ,eq⟩
  rintro ⟨J,hJ,hm,σ,rfl⟩
  obtain ⟨hl,he,_⟩ := J.feasible ha hJ
  have hq := (J.min_cost_iff ha hh hJ).mp hm
  refine ⟨law_permute hl σ,(entropy_permute α _ σ).trans he,?_⟩
  exact isMinOn_iff.mpr fun r h => (gaussianWidth_perm _ σ).trans_le (isMinOn_iff.mp hq r h)

theorem max_cost_iff (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) (hI : I.allowed true α h) :
    IsMaxOn (cost α h) {J | J.allowed true α h} I ↔
      IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} (I.law α h) := by
  constructor
  · intro hm
    apply (orbit11_upper_reduced_iff ha hh).mp
    refine isMaxOn_iff.mpr fun q hq => ?_
    obtain ⟨J,hJ,rfl⟩ := (list_iff ha).mp hq.1
    rw [I.value ha hI,J.value ha hJ]
    exact isMaxOn_iff.mp hm J hJ
  intro hm
  refine isMaxOn_iff.mpr fun J hJ => ?_
  have hj : J.allowed true α h := hJ
  rw [← I.value ha hI,← J.value ha hj]
  exact isMaxOn_iff.mp hm _ (orbit11_list_feasible ha (J.vector_mem ha hj))

theorem max_orbit_iff (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) :
    (Law p ∧ entropy α p = h ∧ IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) ↔
      ∃ I : Orbit11Index n, I.allowed true α h ∧
        IsMaxOn (cost α h) {J | J.allowed true α h} I ∧
        ∃ σ : Equiv.Perm (Fin n), p = I.law α h ∘ σ := by
  constructor
  · intro hm
    obtain ⟨q,hq,hq',σ,eq⟩ := (orbit11_max_iff ha hh).mp hm
    obtain ⟨J,hJ,rfl⟩ := (list_iff ha).mp hq.1
    exact ⟨J,hJ,(J.max_cost_iff ha hh hJ).mpr
      ((orbit11_upper_reduced_iff ha hh).mp hq'),σ,eq⟩
  rintro ⟨J,hJ,hm,σ,rfl⟩
  obtain ⟨hl,he,_⟩ := J.feasible ha hJ
  have hq := (J.max_cost_iff ha hh hJ).mp hm
  refine ⟨law_permute hl σ,(entropy_permute α _ σ).trans he,?_⟩
  exact isMaxOn_iff.mpr fun r h => (isMaxOn_iff.mp hq r h).trans_eq (gaussianWidth_perm _ σ).symm

end Orbit11Index

end Selection
