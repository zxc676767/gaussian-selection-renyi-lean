import Inter11End
import Binary10Window
import Curve10RefAll

noncomputable section
open Real Set Profiles
namespace Selection

variable {n : ℕ} [NeZero n] {u c p : Fin n → ℝ} {α h : ℝ} {i j k : Fin n}

omit [NeZero n] in
theorem inter11_three (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i) :
    2 < (positiveMasses u).card := by
  have hk := hj.trans hjk
  have hi := hk.trans hki
  have hsub : ({u j,u k,u i} : Finset ℝ) ⊆ positiveMasses u := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨mem_positiveMasses.mpr ⟨j,hj,rfl⟩,mem_positiveMasses.mpr ⟨k,hk,rfl⟩,
      mem_positiveMasses.mpr ⟨i,hi,rfl⟩⟩
  refine lt_of_lt_of_le ?_ (Finset.card_le_card hsub)
  simp [Finset.card_insert_of_not_mem,hjk.ne,hki.ne,(hjk.trans hki).ne]

theorem PriceSolution.inter11_regular_triad (hs : PriceSolution α h u c)
    (ha : 1 < α) (hu : α ≤ 1.25)
    (hj : 0 < u j) (hjk : u j < u k) (hki : u k < u i)
    (hm : ∀ l, 0 < u l → l ≠ i → l ≠ j → u l = u k)
    (hmin : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u) :
    1/37 < α-1 ∧ Curve10RegularTriad u c i j k := by
  have hb : 1/70 < α-1 := lt_of_not_ge fun h =>
    (hs.curve10_ref_two ha h hmin).not_lt (inter11_three hj hjk hki)
  have htop := (hs.curve10_final_variation quad10_closed ha hj hjk hki hm hmin).1
  have hr := hs.curve10_final_region quad10_closed ha hb hj hjk hki hm htop hmin hu
  rcases hr.2 with ⟨hal,hM,ht,_⟩|h
  · exact (hs.inter11_endpoint ha hal.le hj hjk hki hm hmin hM.le ht.le).elim
  exact h

theorem gaussian_inter11_mid_two (ha : 1 < α) (hu : α ≤ 1.25)
    (hp : Law u) (he : entropy α u = h)
    (hn : α-1 ≤ 1/37 ∨ 4 ≤ (positiveSupport u).card ∨ h ≤ binary10Edge α binary10C ∨ log 3 ≤ h)
    (hm : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport u} u) :
    (positiveMasses u).card ≤ 2 := by
  obtain ⟨v,hs⟩ := curve10_face_solution ha hp he hm
  by_contra! h3
  obtain ⟨i,j,k,hj,hjk,hki,hmid⟩ :=
    (hs.full10_min_shape ha (hs.full10_window quad10_closed) hm).labels h3
  obtain ⟨hb,hwin⟩ := hs.inter11_regular_triad ha hu hj hjk hki hmid hm
  have hN : (positiveSupport u).card = 3 := hwin.1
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
  have hhigh := ((hn.resolve_left hb.not_le).resolve_left (by omega)).resolve_left hlow.not_le
  have hh : log (positiveSupport u).card ≤ entropy α u := by
    rw [he,hN]
    simpa only [Nat.cast_ofNat] using hhigh
  have huni := (entropy_eq_log_support_iff hp ha).mp (le_antisymm (entropy_le_log_support hp ha) hh)
  exact hjk.ne ((huni _ (mem_positiveSupport.mpr hj)).trans
    (huni _ (mem_positiveSupport.mpr (hj.trans hjk))).symm)

theorem gaussian_inter11_min_two
   (ha : 1 < α) (hu : α ≤ 1.25) (hp : Law p) (he : entropy α p = h)
    (hn : α-1 ≤ 1/37 ∨ 4 ≤ (positiveSupport p).card ∨ h ≤ binary10Edge α binary10C ∨ log 3 ≤ h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (positiveMasses p).card ≤ 2 ∧ Reg8Candidate h p := by
  have hloc : IsLocalMinOn gaussianWidth
      {r | Law r ∧ entropy α r = h ∧ positiveSupport r = positiveSupport p} p := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact isMinOn_iff.mp hm r ⟨hr.1,hr.2.1⟩
  obtain ⟨c,hs⟩ := curve10_face_solution ha hp he hloc
  have h2 := gaussian_inter11_mid_two ha hu hp he hn hloc
  exact ⟨h2,reg8_pattern ha hp he h2 (hs.full10_min_shape ha (hs.full10_window quad10_closed) hloc)⟩

theorem gaussian_inter11_min (ha : 1 < α) (hupp : α ≤ 1.25) (hp : Law p) (he : entropy α p = h)
    (hr : α-1 ≤ 1/37 ∨ h ≤ binary10Edge α binary10C ∨ log 3 ≤ h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    ∃ q ∈ reg8List n α h, ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ := by
  obtain ⟨h2,hc⟩ := gaussian_inter11_min_two ha hupp hp he (hr.imp_right Or.inr) hm
  obtain ⟨q,hq,σ,eq⟩ := twoList_orbit ha hp he h2
  have hw := hc.perm σ.symm
  rw [eq,show (q ∘ σ) ∘ σ.symm = q by ext i; simp] at hw
  exact ⟨q,⟨hq,hw⟩,σ,eq⟩

theorem gaussian_inter11_reduced_iff (ha : 1 < α) (hupp : α ≤ 1.25)
    (hr : α-1 ≤ 1/37 ∨ h ≤ binary10Edge α binary10C ∨ log 3 ≤ h)
    (hh : h ∈ Icc 0 (log n)) :
    IsMinOn gaussianWidth (reg8List n α h) p ↔
      IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p := by
  constructor
  · intro hm
    obtain ⟨r,_,hu,he,_,_,hb⟩ := gaussianWidth_extrema ha hh
    have hu' : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} r :=
      isMinOn_iff.mpr fun q hq => (hb q hq.1 hq.2).1
    obtain ⟨q,hq,σ,eq⟩ := gaussian_inter11_min ha hupp hu he hr hu'
    have hw := (congrArg gaussianWidth eq).trans (gaussianWidth_perm q σ)
    refine isMinOn_iff.mpr fun s hs => ?_
    exact (isMinOn_iff.mp hm q hq).trans (hw.symm.trans_le (isMinOn_iff.mp hu' s hs))
  intro hm
  exact isMinOn_iff.mpr fun q hq => isMinOn_iff.mp hm q ⟨hq.1.1,hq.1.2.1⟩

theorem gaussian_inter11_orbit_iff (ha : 1 < α) (hupp : α ≤ 1.25)
    (hr : α-1 ≤ 1/37 ∨ h ≤ binary10Edge α binary10C ∨ log 3 ≤ h)
    (hh : h ∈ Icc 0 (log n)) :
    (Law p ∧ entropy α p = h ∧ IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) ↔
      ∃ q ∈ reg8List n α h, IsMinOn gaussianWidth (reg8List n α h) q ∧
        ∃ σ : Equiv.Perm (Fin n), p = q ∘ σ := by
  constructor
  · rintro ⟨hp,he,hm⟩
    obtain ⟨q,hq,σ,eq⟩ := gaussian_inter11_min ha hupp hp he hr hm
    have hw := (congrArg gaussianWidth eq).trans (gaussianWidth_perm q σ)
    refine ⟨q,hq,(gaussian_inter11_reduced_iff ha hupp hr hh).mpr ?_,σ,eq⟩
    exact isMinOn_iff.mpr fun r h => hw.symm.trans_le (isMinOn_iff.mp hm r h)
  rintro ⟨q,hq,hm,σ,rfl⟩
  have hq' := (gaussian_inter11_reduced_iff ha hupp hr hh).mp hm
  exact ⟨law_permute hq.1.1 σ,(entropy_permute α q σ).trans hq.1.2.1,
    isMinOn_iff.mpr fun r h => (gaussianWidth_perm q σ).trans_le (isMinOn_iff.mp hq' r h)⟩

end Selection
