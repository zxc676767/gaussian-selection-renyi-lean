import List12Decision

/-! When global minimizers at the given fiber have at most two
positive masses, no three-label subroutine or angle remains in
the lower table. The hypothesis is local to (n,α,h). -/
noncomputable section
open Real Set
namespace Selection

variable {n k m r : ℕ} [NeZero n] {p : Fin n → ℝ} {α h : ℝ}

def List12PureHyp (n : ℕ) [NeZero n] (α h : ℝ) : Prop :=
  ∀ p : Fin n → ℝ, Law p → entropy α p = h →
    IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p →
    (positiveMasses p).card ≤ 2

open Classical in
def list12Entries (n : ℕ) (h : ℝ) : Finset ℕ :=
  (Finset.range (n+1)).filter (List12Slot n h)

def list12Values (n : ℕ) (α h : ℝ) : Finset ℝ :=
  (list12Entries n h).image (list12Endpoints α h)

def List12Best (n : ℕ) (α h : ℝ) (r : ℕ) : Prop :=
  r ∈ list12Entries n h ∧ ∀ s ∈ list12Entries n h, list12Endpoints α h r ≤ list12Endpoints α h s

omit [NeZero n] in
theorem list12_entry : r ∈ list12Entries n h ↔ List12Slot n h r := by
  classical
  rw [list12Entries,Finset.mem_filter,Finset.mem_range]
  exact ⟨fun t => t.2,fun t => ⟨Nat.lt_succ_of_le t.2.1,t⟩⟩

theorem list12_pure_row (H : List12PureHyp n α h) (ha : 1 < α)
    (hp : Orbit11Opt false α h p) :
    ∃ k m, ∃ S : Orbit11Strip false n k 0 m h,
      orbit11Track k 0 m α h (1/2) = orbit11Answer false n α h ∧
      (positiveSupport p).card = k+0+m ∧
      ∃ σ : Equiv.Perm (Fin n), p = orbit11Point α h (1/2) S.1 ∘ σ := by
  obtain ⟨I,hI,hv,hr,σ,he⟩ := list12_index ha hp
  obtain ⟨S,hu⟩ := I.strip hI
  have h0 : I.l = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro hl
    have hh : Orbit11Pattern p I.k I.l I.m := by
      rw [he];exact (S.pattern ha hu).perm σ
    have ht := H p hp.1 hp.2.1 hp.2.2
    rw [hh.three hl] at ht
    omega
  have hfix := I.fixed hI h0
  rw [hfix] at hv he
  have he' : ∃ B : I.k+I.l+I.m ≤ n, p = orbit11Point α h (1/2) B ∘ σ :=
    ⟨I.bound,he⟩
  rw [h0] at S hv hr he'
  obtain ⟨_,he'⟩ := he'
  exact ⟨I.k,I.m,S,hv,hr,σ,he'⟩

theorem list12_pure_bound (ha : 1 < α) (hr : r ∈ list12Entries n h) :
    orbit11Answer false n α h ≤ list12Endpoints α h r := by
  obtain ⟨k,m,S,_,he⟩ := (list12_entry.mp hr).realize α
  rw [he]
  exact orbit11_min_benchmark ha k m S

theorem list12_pure_hit (H : List12PureHyp n α h) (ha : 1 < α)
    (hp : Orbit11Opt false α h p) :
    (positiveSupport p).card ∈ list12Entries n h ∧
    list12Endpoints α h (positiveSupport p).card = orbit11Answer false n α h := by
  obtain ⟨k,m,S,hv,hr,_⟩ := list12_pure_row H ha hp
  obtain ⟨hs,hle⟩ := S.endpoint12 α
  rw [hr]
  exact ⟨list12_entry.mpr hs,le_antisymm (hle.trans_eq hv)
    (list12_pure_bound ha (list12_entry.mpr hs))⟩

theorem list12_pure_value (H : List12PureHyp n α h) (ha : 1 < α)
    (hh : h ∈ Icc 0 (log n)) :
    IsLeast (↑(list12Values n α h) : Set ℝ) (orbit11Answer false n α h) := by
  obtain ⟨p,hp⟩ := orbit11_min_achieved ha hh
  obtain ⟨hr,he⟩ := list12_pure_hit H ha hp
  refine ⟨Finset.mem_image.mpr ⟨_,hr,he⟩,?_⟩
  intro y hy
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hy
  exact list12_pure_bound ha hr

theorem list12_best_value (H : List12PureHyp n α h) (ha : 1 < α) (hr : List12Best n α h r) :
    list12Endpoints α h r = orbit11Answer false n α h := by
  obtain ⟨k,m,S,_,_⟩ := (list12_entry.mp hr.1).realize α
  obtain ⟨hp,he,_⟩ := S.feasible ha (show (1:ℝ)/2 ∈ Ioo 0 1 by norm_num)
  have hh : h ∈ Icc 0 (log n) := ⟨(entropy_nonneg hp ha).trans_eq he,
    he.symm.trans_le (entropy_le_log hp ha)⟩
  obtain ⟨p,ho⟩ := orbit11_min_achieved ha hh
  obtain ⟨hs,hv⟩ := list12_pure_hit H ha ho
  exact le_antisymm ((hr.2 _ hs).trans_eq hv) (list12_pure_bound ha hr.1)

theorem list12_pure_support (H : List12PureHyp n α h) (ha : 1 < α) :
    List12Best n α h r ↔
      ∃ p : Fin n → ℝ, Orbit11Opt false α h p ∧ (positiveSupport p).card = r := by
  constructor
  · intro hr
    obtain ⟨k,m,S,hs,hv⟩ := (list12_entry.mp hr.1).realize α
    have hu : (1:ℝ)/2 ∈ Ioo 0 1 := by norm_num
    have he := hv.symm.trans (list12_best_value H ha hr)
    exact ⟨_,(orbit11_opt_iff ha).mpr ⟨k,0,m,S,_,hu,he,Equiv.refl _,rfl⟩,
      (S.size ha hu).trans hs⟩
  rintro ⟨p,hp,rfl⟩
  obtain ⟨hs,hv⟩ := list12_pure_hit H ha hp
  exact ⟨hs,fun _ ht => hv.trans_le (list12_pure_bound ha ht)⟩

theorem list12_pure_iff (H : List12PureHyp n α h) (ha : 1 < α) :
    Orbit11Opt false α h p ↔
      ∃ k m, ∃ S : Orbit11Strip false n k 0 m h,
        List12Best n α h (k+0+m) ∧
        orbit11Track k 0 m α h (1/2) = list12Endpoints α h (k+0+m) ∧
        ∃ σ : Equiv.Perm (Fin n), p = orbit11Point α h (1/2) S.1 ∘ σ := by
  constructor
  · intro hp
    obtain ⟨k,m,S,hv,hr,he⟩ := list12_pure_row H ha hp
    have ht := (list12_pure_support H ha).mpr ⟨p,hp,hr⟩
    exact ⟨k,m,S,ht,hv.trans (list12_best_value H ha ht).symm,he⟩
  rintro ⟨k,m,S,ht,hv,he⟩
  exact (orbit11_opt_iff ha).mpr ⟨k,0,m,S,1/2,by norm_num,
    hv.trans (list12_best_value H ha ht),he⟩

end Selection
