import List11Growth

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

variable {n r : ℕ} [NeZero n] {α h : ℝ} {q : Fin (n+1) → ℝ}

theorem list11_prior (ha : 1 < α) (hr : r ≤ n) :
    r ∈ Orbit11Supports false (n+1) α h ↔ r ∈ Orbit11Supports false n α h ∧
      orbit11Answer false n α h = orbit11Answer false (n+1) α h := by
  constructor
  · rintro ⟨k,l,m,S,rfl,ht⟩
    obtain ⟨u,hu,hw⟩ := (S.has_winner ha le_rfl le_rfl).mp ht
    have hv := S.min_transfer ha hr (Nat.le_succ n) hu hw
    exact ⟨⟨k,l,m,S.change hr,rfl,
      ((S.change hr).has_winner ha le_rfl le_rfl).mpr ⟨u,hu,hv⟩⟩,hv.symm.trans hw⟩
  rintro ⟨⟨k,l,m,S,rfl,ht⟩,he⟩
  obtain ⟨u,hu,hw⟩ := (S.has_winner ha le_rfl le_rfl).mp ht
  let T := S.change (hr.trans (Nat.le_succ n))
  exact ⟨k,l,m,T,rfl,(T.has_winner ha le_rfl le_rfl).mpr ⟨u,hu,hw.trans he⟩⟩

theorem list11_new (hn : 3 ≤ n) (ha : 1 < α) (hh : 0 < h) (hu : h ≤ log n)
    (hd : List11Dichotomy (n+1) α h) (hq : q ∈ fullList (n+1) α h)
    (hQ : TwoPattern q 1 n) :
    n+1 ∈ Orbit11Supports false (n+1) α h ↔
      gaussianWidth q ≤ orbit11Answer false n α h := by
  have he := list11_step hn ha hh hu hd hq hQ
  rw [orbit11_supports_iff ha]
  constructor
  · rintro ⟨p,ho,hc⟩
    obtain ⟨σ,rfl⟩ := list11_new_row hn ha hh hu hd hq hQ ho hc
    have hw := orbit11_min_answer ha ho.1 ho.2.1 ho.2.2
    rw [gaussianWidth_perm,he] at hw
    exact hw.ge.trans (min_le_left _ _)
  intro hw
  rw [min_eq_right hw] at he
  exact ⟨q,⟨hq.1.1,hq.1.2.1,(orbit11_min_test ha hq.1.1 hq.1.2.1).mpr he.symm⟩,
    hQ.support_card.trans (Nat.add_comm _ _)⟩

theorem list11_next (hn : 3 ≤ n) (ha : 1 < α) (hh : 0 < h) (hu : h ≤ log n)
    (hd : List11Dichotomy (n+1) α h) (hq : q ∈ fullList (n+1) α h)
    (hQ : TwoPattern q 1 n) :
    r ∈ Orbit11Supports false (n+1) α h ↔
      (r ∈ Orbit11Supports false n α h ∧ orbit11Answer false n α h ≤ gaussianWidth q) ∨
      (r = n+1 ∧ gaussianWidth q ≤ orbit11Answer false n α h) := by
  by_cases hr : r ≤ n
  · rw [list11_prior ha hr,list11_step hn ha hh hu hd hq hQ]
    have hne : r ≠ n+1 := by omega
    constructor
    · rintro ⟨h,he⟩
      exact Or.inl ⟨h,he.le.trans (min_le_right _ _)⟩
    rintro (⟨h,he⟩|⟨h,_⟩)
    · exact ⟨h,(min_eq_left he).symm⟩
    exact (hne h).elim
  have ho : r ∉ Orbit11Supports false n α h := by
    rintro ⟨k,l,m,S,rfl,_⟩
    exact hr S.1
  constructor
  · intro h
    have hr' : r ≤ n+1 := by
      obtain ⟨k,l,m,S,rfl,_⟩ := h
      exact S.1
    have eq : r = n+1 := by omega
    subst r
    exact Or.inr ⟨rfl,(list11_new hn ha hh hu hd hq hQ).mp h⟩
  rintro (⟨h,_⟩|⟨rfl,h⟩)
  · exact (ho h).elim
  exact (list11_new hn ha hh hu hd hq hQ).mpr h

end Selection
