import Triad12Proof
import Triad12Closed

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open Profiles
variable {n : ℕ} [NeZero n] {u c p : Fin n → ℝ} {α h : ℝ}

/-- At any positive finite size, a fixed-face local minimum has at most
two distinct positive masses throughout the range 1 < α ≤ 9/8. -/
theorem PriceSolution.triad12_eighth (hs : PriceSolution α h u c)
    (ha : 1 < α) (hr : α-1 ≤ 1/8)
    (hm : IsLocalMinOn gaussianWidth (full10Face α h u) u) :
    (positiveMasses u).card ≤ 2 :=
  hs.triad12_exclusion triad12_closed ha hr hm

theorem gaussian_triad12_eighth_min_two
   (ha : 1 < α) (hr : α-1 ≤ 1/8) (hp : Law p) (he : entropy α p = h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (positiveMasses p).card ≤ 2 ∧ Reg8Candidate h p := by
  have hloc : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport p} p := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact isMinOn_iff.mp hm r ⟨hr.1,hr.2.1⟩
  obtain ⟨c,hs⟩ := curve10_face_solution ha hp he hloc
  have h2 := hs.triad12_eighth ha hr hloc
  exact ⟨h2,reg8_pattern ha hp he h2 (hs.full10_min_shape ha (hs.full10_window quad10_closed) hloc)⟩

theorem gaussian_triad12_eighth_min (ha : 1 < α) (hr : α-1 ≤ 1/8) (hp : Law p) (he : entropy α p = h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    ∃ q ∈ reg8List n α h, ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ := by
  obtain ⟨h2,hc⟩ := gaussian_triad12_eighth_min_two ha hr hp he hm
  obtain ⟨q,hq,σ,eq⟩ := twoList_orbit ha hp he h2
  have hw := hc.perm σ.symm
  rw [eq,show (q ∘ σ) ∘ σ.symm = q by ext i; simp] at hw
  exact ⟨q,⟨hq,hw⟩,σ,eq⟩

theorem gaussian_triad12_eighth_reduced_iff (ha : 1 < α) (hr : α-1 ≤ 1/8)
    (hh : h ∈ Icc 0 (log n)) :
    IsMinOn gaussianWidth (reg8List n α h) p ↔
      IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p := by
  constructor
  · intro hm
    obtain ⟨r,_,hu,he,_,_,hb⟩ := gaussianWidth_extrema ha hh
    have hu' : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} r :=
      isMinOn_iff.mpr fun q hq => (hb q hq.1 hq.2).1
    obtain ⟨q,hq,σ,eq⟩ := gaussian_triad12_eighth_min ha hr hu he hu'
    have hw := (congrArg gaussianWidth eq).trans (gaussianWidth_perm q σ)
    refine isMinOn_iff.mpr fun s hs => ?_
    exact (isMinOn_iff.mp hm q hq).trans (hw.symm.trans_le (isMinOn_iff.mp hu' s hs))
  intro hm
  exact isMinOn_iff.mpr fun q hq => isMinOn_iff.mp hm q ⟨hq.1.1,hq.1.2.1⟩

theorem gaussian_triad12_eighth_orbit_iff (ha : 1 < α) (hr : α-1 ≤ 1/8)
    (hh : h ∈ Icc 0 (log n)) :
    (Law p ∧ entropy α p = h ∧ IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) ↔
      ∃ q ∈ reg8List n α h, IsMinOn gaussianWidth (reg8List n α h) q ∧
        ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ := by
  constructor
  · rintro ⟨hp,he,hm⟩
    obtain ⟨q,hq,σ,eq⟩ := gaussian_triad12_eighth_min ha hr hp he hm
    have hw := (congrArg gaussianWidth eq).trans (gaussianWidth_perm q σ)
    refine ⟨q,hq,(gaussian_triad12_eighth_reduced_iff ha hr hh).mpr ?_,σ,eq⟩
    exact isMinOn_iff.mpr fun r h => hw.symm.trans_le (isMinOn_iff.mp hm r h)
  rintro ⟨q,hq,hm,σ,rfl⟩
  have hq' := (gaussian_triad12_eighth_reduced_iff ha hr hh).mp hm
  exact ⟨law_permute hq.1.1 σ,(entropy_permute α q σ).trans hq.1.2.1,
    isMinOn_iff.mpr fun r h => (gaussianWidth_perm q σ).trans_le (isMinOn_iff.mp hq' r h)⟩

end Selection
