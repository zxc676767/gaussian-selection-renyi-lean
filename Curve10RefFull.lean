import Curve10RefOrbits

/-! Explicit finite minimization including all ties in the order and
entropy ranges of the refined exclusion. -/
noncomputable section
open Real Set
namespace Selection
variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {α h : ℝ}

theorem gaussian_curve10_ref_full_candidate (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hr : α-1 ≤ 1/70 ∨ 24/17 ≤ α ∨ 59 ≤ h ∨ (α-1 ≤ 1/37 ∧ 42.35 ≤ h) ∨
      1 + rankN (√111) < (positiveSupport p).card ∨
      (α-1 ≤ 1/37 ∧ 1 + rankN (√77.7) < (positiveSupport p).card))
    (hm : IsLocalMinOn gaussianWidth
      {q | Law q ∧ entropy α q = h ∧ positiveSupport q = positiveSupport p} p) :
    ∃ q ∈ reg8List n α h, ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ := by
  obtain ⟨v,hs⟩ := curve10_face_solution ha hp he hm
  rcases le_or_gt (α-1) (1/37) with h37|h37
  · have h2 : (positiveMasses p).card ≤ 2 := by
      rcases hr with h|h|h|h|h|h
      · exact hs.curve10_ref_two ha h hm
      · exact (smallEnd_no_repeat (hs.local_small_end h hm)).1
      · exact gaussian_curve10_ref_face_low ha hp he h37 (Or.inr (by linarith only [h])) hm
      · exact gaussian_curve10_ref_face_low ha hp he h37 (Or.inr h.2) hm
      · exact gaussian_curve10_ref_face_two ha hp he (Or.inr (Or.inr (Or.inl h))) hm
      exact gaussian_curve10_ref_face_low ha hp he h37 (Or.inl h.2) hm
    exact reg8_list_orbit ha hp he h2 (hs.short9_min_shape ha (Or.inl h37) hm)
  have hsmall : smallEnd p := by
    by_contra hns
    have hr' : gap9Radius (α-1) ≤ √111 := by
      rw [gap9Radius]
      exact sqrt_le_sqrt (show 3/(α-1) ≤ 111 from
        (div_le_iff₀ (sub_pos.mpr ha)).mpr (by linarith only [h37]))
    have hn := (hs.gap9_min_exception ha hm hns).trans
      (Nat.add_le_add_left (curve10_ref_rank_mono hr') _)
    have hh : h < 59 := by
      linarith only [curve10_ref_rank_entropy ha hp he (by norm_num) (by norm_num) hn]
    rcases hr with h|h|h|h|h|h
    · linarith only [h,h37]
    · exact hns (hs.local_small_end h hm)
    · exact hh.not_le h
    · exact h37.not_le h.1
    · exact h.not_le hn
    exact h37.not_le h.1
  obtain ⟨h2,hn⟩ := smallEnd_no_repeat hsmall
  obtain ⟨q,hq,σ,eq⟩ := twoList_orbit ha hp he h2
  have hw : Reg8Candidate h p := Or.inl (min_left_label ha hp he h2 hn).2
  have hw' := hw.perm σ.symm
  rw [eq,show (q ∘ σ) ∘ σ.symm = q by ext i; simp] at hw'
  exact ⟨q,⟨hq,hw'⟩,σ,eq⟩

theorem gaussian_curve10_ref_full_min (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hr : α-1 ≤ 1/70 ∨ 24/17 ≤ α ∨ 59 ≤ h ∨ (α-1 ≤ 1/37 ∧ 42.35 ≤ h))
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    ∃ q ∈ reg8List n α h, ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ := by
  apply gaussian_curve10_ref_full_candidate ha hp he
    (hr.imp_right (fun h₁ => h₁.imp_right (fun h₂ => h₂.imp_right Or.inl)))
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact isMinOn_iff.mp hm q ⟨hq.1,hq.2.1⟩

theorem gaussian_curve10_ref_full_reduced_iff (ha : 1 < α)
    (hr : α-1 ≤ 1/70 ∨ 24/17 ≤ α ∨ 59 ≤ h ∨ (α-1 ≤ 1/37 ∧ 42.35 ≤ h))
    (hh : h ∈ Icc 0 (log n)) :
    IsMinOn gaussianWidth (reg8List n α h) p ↔
      IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p := by
  constructor
  · intro hm
    obtain ⟨r,_,hu,he,_,_,hb⟩ := gaussianWidth_extrema ha hh
    have hu' : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} r :=
      isMinOn_iff.mpr fun q hq => (hb q hq.1 hq.2).1
    obtain ⟨q,hq,σ,eq⟩ := gaussian_curve10_ref_full_min ha hu he hr hu'
    have hw := (congrArg gaussianWidth eq).trans (gaussianWidth_perm q σ)
    refine isMinOn_iff.mpr fun s hs => ?_
    exact (isMinOn_iff.mp hm q hq).trans (hw.symm.trans_le (isMinOn_iff.mp hu' s hs))
  intro hm
  exact isMinOn_iff.mpr fun q hq => isMinOn_iff.mp hm q ⟨hq.1.1,hq.1.2.1⟩

theorem gaussian_curve10_ref_full_orbit_iff (ha : 1 < α)
    (hr : α-1 ≤ 1/70 ∨ 24/17 ≤ α ∨ 59 ≤ h ∨ (α-1 ≤ 1/37 ∧ 42.35 ≤ h))
    (hh : h ∈ Icc 0 (log n)) :
    (Law p ∧ entropy α p = h ∧ IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) ↔
      ∃ q ∈ reg8List n α h, IsMinOn gaussianWidth (reg8List n α h) q ∧
        ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ := by
  constructor
  · rintro ⟨hp,he,hm⟩
    obtain ⟨q,hq,σ,eq⟩ := gaussian_curve10_ref_full_min ha hp he hr hm
    have hw := (congrArg gaussianWidth eq).trans (gaussianWidth_perm q σ)
    refine ⟨q,hq,(gaussian_curve10_ref_full_reduced_iff ha hr hh).mpr ?_,σ,eq⟩
    exact isMinOn_iff.mpr fun r h => hw.symm.trans_le (isMinOn_iff.mp hm r h)
  rintro ⟨q,hq,hm,σ,rfl⟩
  have hq' := (gaussian_curve10_ref_full_reduced_iff ha hr hh).mp hm
  exact ⟨law_permute hq.1.1 σ,(entropy_permute α q σ).trans hq.1.2.1,
    isMinOn_iff.mpr fun r h => (gaussianWidth_perm q σ).trans_le (isMinOn_iff.mp hq' r h)⟩

end Selection
