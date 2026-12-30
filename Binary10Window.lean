import Curve10Final
import Binary10Ratio

/-! The remaining three-point window has a strictly positive entropy floor. -/
noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} [NeZero n] {u p : Fin n → ℝ} {α h : ℝ}

theorem binary10_ref_mid_two (ht : Slide10Test)
    (hl : 1.1 ≤ α) (hu : α ≤ 1.25)
    (hp : Law u) (he : entropy α u = h)
    (hn : 4 ≤ (positiveSupport u).card ∨ h ≤ binary10Edge α binary10C ∨ log 3 ≤ h)
    (hm : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u) :
    (positiveMasses u).card ≤ 2 := by
  have ha : 1 < α := by linarith only [hl]
  obtain ⟨v,hs⟩ := curve10_face_solution ha hp he hm
  by_contra! h3
  obtain ⟨i,j,k,hj,hjk,hki,hmid⟩ := (hs.full10_min_shape ha (hs.full10_window ht) hm).labels h3
  have hb : 1/70 < α-1 := by linarith only [hl]
  have htop : v i = 0 := by
    obtain ⟨l,hl',hl0⟩ := hs.top
    by_cases e : l = i
    · exact e ▸ hl0
    have hlt : u l < u i := by
      by_cases e' : l = j
      · exact e'.symm ▸ hjk.trans hki
      exact (hmid l hl' e e').trans_lt hki
    obtain ⟨_,_,_,hv⟩ := hs.price
    linarith only [hl0,hs.ordered ha hl' hlt,(hv i (hj.trans (hjk.trans hki))).1]
  have hr := hs.curve10_final_region ht ha hb hj hjk hki hmid htop hm hu
  rcases hr.2 with h|⟨_,hwin⟩
  · exact h.1.not_le hl

  have hmax (l : Fin n) : u l ≤ u i := by
    by_cases hli : l = i
    · exact le_of_eq (congrArg u hli)
    by_cases hlj : l = j
    · exact (congrArg u hlj).trans_le (hjk.trans hki).le
    rcases lt_or_ge 0 (u l) with hl'|hl'
    · exact (hmid l hl' hli hlj).trans_le hki.le
    exact hl'.trans (hj.trans (hjk.trans hki)).le
  have hlow := binary10_limit ha hp (hj.trans hjk) hki hmax hwin.2.1
  rw [he] at hlow
  exact (gaussian_curve10_final_mid_two ht hl hu hp he
    (hn.imp_right (fun h' => h'.resolve_left hlow.not_le)) hm).not_lt h3

theorem binary10_ref_min_two (ht : Slide10Test)
    (hl : 1.1 ≤ α) (hu : α ≤ 1.25) (hp : Law p) (he : entropy α p = h)
    (hn : 4 ≤ (positiveSupport p).card ∨ h ≤ binary10Edge α binary10C ∨ log 3 ≤ h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (positiveMasses p).card ≤ 2 ∧ Reg8Candidate h p := by
  have ha : 1 < α := by linarith only [hl]
  have hloc : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport p} p := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact isMinOn_iff.mp hm r ⟨hr.1,hr.2.1⟩
  obtain ⟨c,hs⟩ := curve10_face_solution ha hp he hloc
  have h2 := binary10_ref_mid_two ht hl hu hp he hn hloc
  exact ⟨h2,reg8_pattern ha hp he h2 (hs.full10_min_shape ha (hs.full10_window ht) hloc)⟩

theorem binary10_ref_min (ht : Slide10Test) (hl : 1.1 ≤ α) (hupp : α ≤ 1.25) (hp : Law p) (he : entropy α p = h)
    (hr : h ≤ binary10Edge α binary10C ∨ log 3 ≤ h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    ∃ q ∈ reg8List n α h, ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ := by
  have ha : 1 < α := by linarith only [hl]
  obtain ⟨h2,hc⟩ := binary10_ref_min_two ht hl hupp hp he (Or.inr hr) hm
  obtain ⟨q,hq,σ,eq⟩ := twoList_orbit ha hp he h2
  have hw := hc.perm σ.symm
  rw [eq,show (q ∘ σ) ∘ σ.symm = q by ext i; simp] at hw
  exact ⟨q,⟨hq,hw⟩,σ,eq⟩

theorem binary10_ref_reduced_iff (ht : Slide10Test) (hl : 1.1 ≤ α) (hupp : α ≤ 1.25)
    (hr : h ≤ binary10Edge α binary10C ∨ log 3 ≤ h)
    (hh : h ∈ Icc 0 (log n)) :
    IsMinOn gaussianWidth (reg8List n α h) p ↔
      IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p := by
  have ha : 1 < α := by linarith only [hl]
  constructor
  · intro hm
    obtain ⟨r,_,hu,he,_,_,hb⟩ := gaussianWidth_extrema ha hh
    have hu' : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} r :=
      isMinOn_iff.mpr fun q hq => (hb q hq.1 hq.2).1
    obtain ⟨q,hq,σ,eq⟩ := binary10_ref_min ht hl hupp hu he hr hu'
    have hw := (congrArg gaussianWidth eq).trans (gaussianWidth_perm q σ)
    refine isMinOn_iff.mpr fun s hs => ?_
    exact (isMinOn_iff.mp hm q hq).trans (hw.symm.trans_le (isMinOn_iff.mp hu' s hs))
  intro hm
  exact isMinOn_iff.mpr fun q hq => isMinOn_iff.mp hm q ⟨hq.1.1,hq.1.2.1⟩

theorem binary10_ref_orbit_iff (ht : Slide10Test) (hl : 1.1 ≤ α) (hupp : α ≤ 1.25)
    (hr : h ≤ binary10Edge α binary10C ∨ log 3 ≤ h)
    (hh : h ∈ Icc 0 (log n)) :
    (Law p ∧ entropy α p = h ∧ IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) ↔
      ∃ q ∈ reg8List n α h, IsMinOn gaussianWidth (reg8List n α h) q ∧
        ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ := by
  constructor
  · rintro ⟨hp,he,hm⟩
    obtain ⟨q,hq,σ,eq⟩ := binary10_ref_min ht hl hupp hp he hr hm
    have hw := (congrArg gaussianWidth eq).trans (gaussianWidth_perm q σ)
    refine ⟨q,hq,(binary10_ref_reduced_iff ht hl hupp hr hh).mpr ?_,σ,eq⟩
    exact isMinOn_iff.mpr fun r h => hw.symm.trans_le (isMinOn_iff.mp hm r h)
  rintro ⟨q,hq,hm,σ,rfl⟩
  have hq' := (binary10_ref_reduced_iff ht hl hupp hr hh).mp hm
  exact ⟨law_permute hq.1.1 σ,(entropy_permute α q σ).trans hq.1.2.1,
    isMinOn_iff.mpr fun r h => (gaussianWidth_perm q σ).trans_le (isMinOn_iff.mp hq' r h)⟩

end Selection
