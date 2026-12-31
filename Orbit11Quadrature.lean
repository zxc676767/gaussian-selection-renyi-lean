import Orbit11Threshold
import Orbit11Sharp

/-! Exact endpoint values via integrals of strict threshold tests. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} [NeZero n] {α h : ℝ} {p : Fin n → ℝ}

theorem orbit11_min_answer (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    orbit11Answer false n α h = gaussianWidth p := by
  obtain ⟨I,hI,σ,eq⟩ := Orbit11Index.min_cover ha hp he hm
  refine orbit11_answer ha ?_ I hI.1 σ eq
  intro q hq hh
  exact neg_le_neg (isMinOn_iff.mp hm q ⟨hq,hh⟩)

theorem orbit11_min_test (ha : 1 < α) (hp : Law p) (he : entropy α p = h) :
    IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p ↔
      gaussianWidth p = orbit11Answer false n α h := by
  refine ⟨fun hm => (orbit11_min_answer ha hp he hm).symm,?_⟩
  intro hq
  obtain ⟨r,_,hu,hr,_,_,hb⟩ := gaussianWidth_extrema (n := n) ha
    ⟨(entropy_nonneg hp ha).trans_eq he,he.symm.trans_le (entropy_le_log hp ha)⟩
  have hu' : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} r :=
    isMinOn_iff.mpr fun q hq => (hb q hq.1 hq.2).1
  rw [orbit11_min_answer ha hu hr hu'] at hq
  refine isMinOn_iff.mpr fun s hs => ?_
  rw [hq]
  exact isMinOn_iff.mp hu' s hs

theorem orbit11_min_direct (ha : 1 < α) :
    (Law p ∧ entropy α p = h ∧ IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) ↔
      ∃ k l m, ∃ S : Orbit11Strip false n k l m h, ∃ u ∈ Ioo (0:ℝ) 1,
        orbit11Track k l m α h u = orbit11Answer false n α h ∧
        ∃ σ : Equiv.Perm (Fin n), p = orbit11Point α h u S.1 ∘ σ := by
  constructor
  · rintro ⟨hp,he,hm⟩
    obtain ⟨I,hI,σ,eq⟩ := Orbit11Index.min_cover ha hp he hm
    obtain ⟨S,hu⟩ := I.strip hI.1
    obtain ⟨he',hw⟩ := I.track ha hI.1
    refine ⟨_,_,_,S,I.u,hu,?_,σ,?_⟩
    · rw [hw,orbit11_min_answer ha hp he hm,eq,gaussianWidth_perm,I.value ha hI.1]
    rw [he']
    exact eq
  rintro ⟨k,l,m,S,u,hu,ht,σ,rfl⟩
  obtain ⟨hp,he,hw⟩ := S.feasible ha hu
  have hl := law_permute hp σ
  have hr := (entropy_permute α _ σ).trans he
  exact ⟨hl,hr,(orbit11_min_test ha hl hr).mpr ((gaussianWidth_perm _ σ).trans (hw.trans ht))⟩

theorem orbit11_max_answer (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hm : IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    orbit11Answer true n α h = gaussianWidth p := by
  obtain ⟨I,hI,σ,eq⟩ := Orbit11Index.max_cover ha hp he hm
  refine orbit11_answer ha ?_ I hI.1 σ eq
  intro q hq hh
  exact isMaxOn_iff.mp hm q ⟨hq,hh⟩

theorem orbit11_max_test (ha : 1 < α) (hp : Law p) (he : entropy α p = h) :
    IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p ↔
      gaussianWidth p = orbit11Answer true n α h := by
  refine ⟨fun hm => (orbit11_max_answer ha hp he hm).symm,?_⟩
  intro hq
  obtain ⟨_,r,_,_,hu,hr,hb⟩ := gaussianWidth_extrema (n := n) ha
    ⟨(entropy_nonneg hp ha).trans_eq he,he.symm.trans_le (entropy_le_log hp ha)⟩
  have hu' : IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} r :=
    isMaxOn_iff.mpr fun q hq => (hb q hq.1 hq.2).2
  rw [orbit11_max_answer ha hu hr hu'] at hq
  refine isMaxOn_iff.mpr fun s hs => ?_
  rw [hq]
  exact isMaxOn_iff.mp hu' s hs

theorem orbit11_max_direct (ha : 1 < α) :
    (Law p ∧ entropy α p = h ∧ IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) ↔
      ∃ k l m, ∃ S : Orbit11Strip true n k l m h, ∃ u ∈ Ioo (0:ℝ) 1,
        orbit11Track k l m α h u = orbit11Answer true n α h ∧
        ∃ σ : Equiv.Perm (Fin n), p = orbit11Point α h u S.1 ∘ σ := by
  constructor
  · rintro ⟨hp,he,hm⟩
    obtain ⟨I,hI,σ,eq⟩ := Orbit11Index.max_cover ha hp he hm
    obtain ⟨S,hu⟩ := I.strip hI.1
    obtain ⟨he',hw⟩ := I.track ha hI.1
    refine ⟨_,_,_,S,I.u,hu,?_,σ,?_⟩
    · rw [hw,orbit11_max_answer ha hp he hm,eq,gaussianWidth_perm,I.value ha hI.1]
    rw [he']
    exact eq
  rintro ⟨k,l,m,S,u,hu,ht,σ,rfl⟩
  obtain ⟨hp,he,hw⟩ := S.feasible ha hu
  have hl := law_permute hp σ
  have hr := (entropy_permute α _ σ).trans he
  exact ⟨hl,hr,(orbit11_max_test ha hl hr).mpr ((gaussianWidth_perm _ σ).trans (hw.trans ht))⟩

end Selection
