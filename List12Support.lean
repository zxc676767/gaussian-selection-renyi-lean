import List12Cost

/-! Global classification of all minimizing support sizes at any order.
The table has one score per integer r, shared across all ambient dimensions. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n r : ℕ} {α h : ℝ} {p : Fin n → ℝ}

def List12Win (n : ℕ) (α h : ℝ) (r : ℕ) : Prop :=
  List12Slot n h r ∧ ∀ s, List12Slot n h s → list12Cost α h r ≤ list12Cost α h s

variable [NeZero n]

theorem list12_cover (ha : 1 < α) (ho : Orbit11Opt false α h p) :
    List12Slot n h (positiveSupport p).card ∧
      list12Cost α h (positiveSupport p).card = orbit11Answer false n α h := by
  obtain ⟨hp,he,hm⟩ := ho
  obtain ⟨I,hI,σ,eq⟩ := Orbit11Index.min_cover ha hp he hm
  obtain ⟨S,hu⟩ := I.strip hI.1
  obtain ⟨hq,hw⟩ := I.track ha hI.1
  have hv : orbit11Track I.k I.l I.m α h I.u = orbit11Answer false n α h := by
    rw [hw,orbit11_min_answer ha hp he hm,eq,gaussianWidth_perm,I.value ha hI.1]
  rw [eq,orbit11_support_perm,←hq,S.size ha hu]
  rcases Nat.eq_zero_or_pos I.l with hl|hl
  · rw [I.fixed hI.1 hl,hl] at hv
    rw [hl] at S ⊢
    obtain ⟨T,hle⟩ := S.endpoint12 α
    exact ⟨T,le_antisymm (((T.le_endpoints ha).trans hle).trans_eq hv) (T.bound ha)⟩
  obtain ⟨hk,hl',hm',ht,hv'⟩ := S.third12 ha hl hu hv
  have hr : I.k+I.l+I.m = 3 := by rw [hk,hl',hm']
  have hn : 3 ≤ n := hr.symm.trans_le S.1
  rw [hr]
  refine ⟨⟨by decide,hn,Or.inr ⟨ht.2.2.1,by simpa using ht.2.2.2.2.1⟩⟩,?_⟩
  rw [list12Cost,if_pos ⟨rfl,ht⟩]
  exact hv'

theorem List12Win.value (hw : List12Win n α h r) (ha : 1 < α) :
    list12Cost α h r = orbit11Answer false n α h := by
  obtain ⟨_,_,_,T,_,hu,_,_⟩ := hw.1.realize_cost ha
  obtain ⟨hp,he,_⟩ := T.feasible ha hu
  have hh : h ∈ Icc 0 (log n) :=
    ⟨(entropy_nonneg hp ha).trans_eq he,he.symm.trans_le (entropy_le_log hp ha)⟩
  obtain ⟨_,ho⟩ := orbit11_min_achieved ha hh
  obtain ⟨S,hs⟩ := list12_cover ha ho
  exact le_antisymm ((hw.2 _ S).trans_eq hs) (hw.1.bound ha)

theorem list12_win_iff (ha : 1 < α) :
    List12Win n α h r ↔ ∃ p : Fin n → ℝ,
      Orbit11Opt false α h p ∧ (positiveSupport p).card = r := by
  constructor
  · intro hw
    obtain ⟨k,l,m,T,u,hu,hr,hv⟩ := hw.1.realize_cost ha
    have he := hv.symm.trans (hw.value ha)
    exact ⟨_,(orbit11_opt_iff ha).mpr ⟨k,l,m,T,u,hu,he,Equiv.refl _,rfl⟩,
      (T.size ha hu).trans hr⟩
  rintro ⟨p,ho,rfl⟩
  obtain ⟨S,hv⟩ := list12_cover ha ho
  exact ⟨S,fun _ T => hv.trans_le (T.bound ha)⟩

/-- Every minimizing support cardinality, including isolated ties. No
dimension-dependent family of three-level arc searches occurs on the right. -/
theorem list12_support (ha : 1 < α) (hh : 0 < h) :
    r ∈ Orbit11Supports false n α h ↔
      ⌈exp h⌉₊ ≤ r ∧ r ≤ n ∧
        ∀ s : ℕ, ⌈exp h⌉₊ ≤ s → s ≤ n → list12Cost α h r ≤ list12Cost α h s := by
  rw [orbit11_supports_iff ha,← list12_win_iff ha,List12Win]
  simp only [list12_slot_iff hh,and_assoc,and_imp]

theorem list12_test (ha : 1 < α) (hp : Law p) (he : entropy α p = h) :
    IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p ↔
      List12Win n α h (positiveSupport p).card ∧
      gaussianWidth p = list12Cost α h (positiveSupport p).card := by
  constructor
  · intro hm
    have ho : Orbit11Opt false α h p := ⟨hp,he,hm⟩
    exact ⟨(list12_win_iff ha).mpr ⟨p,ho,rfl⟩,
      (orbit11_min_answer ha hp he hm).symm.trans (list12_cover ha ho).2.symm⟩
  rintro ⟨hw,hv⟩
  exact (orbit11_min_test ha hp he).mpr (hv.trans (hw.value ha))

end Selection
