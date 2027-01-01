import List12Tail

/-! The single comparison for adding one extra label. -/
noncomputable section
open Real Set
namespace Selection

variable {n r : ℕ} [NeZero n] {α h : ℝ}

theorem list12_size_iff (ha : 1 < α) :
    r ∈ Orbit11Supports false n α h ↔ List12Win n α h r :=
  (orbit11_supports_iff ha).trans (list12_win_iff ha).symm

theorem list12_next (ha : 1 < α) (hn : 3 ≤ n) (hh : 0 < h) (hu : h ≤ log n) :
    r ∈ Orbit11Supports false (n+1) α h ↔
      (r ∈ Orbit11Supports false n α h ∧
        orbit11Answer false n α h ≤ list12QCost α h (n+1)) ∨
      (r = n+1 ∧ list12QCost α h (n+1) ≤ orbit11Answer false n α h) := by
  rw [list12_size_iff ha,list12_size_iff ha,
    list12_tail_test ha hn hh hu (Nat.le_succ n)]
  constructor
  · rintro (⟨hw,hc⟩|⟨hr,hr',hc,_⟩)
    · exact Or.inl ⟨hw,hc _ (Nat.lt_succ_self n) le_rfl⟩
    have he : r = n+1 := by omega
    exact Or.inr ⟨he,by rwa [←he]⟩
  rintro (⟨hw,hc⟩|⟨rfl,hc⟩)
  · exact Or.inl ⟨hw,fun s h h' => by rw [show s=n+1 by omega];exact hc⟩
  exact Or.inr ⟨Nat.lt_succ_self n,le_rfl,hc,fun s h h' => by rw [show s=n+1 by omega]⟩

theorem list12_next_value (ha : 1 < α) (hn : 3 ≤ n) (hh : 0 < h) (hu : h ≤ log n) :
    orbit11Answer false (n+1) α h =
      min (orbit11Answer false n α h) (list12QCost α h (n+1)) := by
  rcases le_total (orbit11Answer false n α h) (list12QCost α h (n+1)) with he|he
  · obtain ⟨p,ho⟩ := orbit11_min_achieved (n := n) ha ⟨hh.le,hu⟩
    have hprev := (orbit11_supports_iff ha).mpr ⟨p,ho,rfl⟩
    have hw := (list12_size_iff ha).mp ((list12_next ha hn hh hu).mpr (Or.inl ⟨hprev,he⟩))
    rw [min_eq_left he,←hw.value ha]
    exact (list12_cover ha ho).2
  have hw := (list12_size_iff ha).mp ((list12_next ha hn hh hu).mpr (Or.inr ⟨rfl,he⟩))
  rw [min_eq_right he,←hw.value ha,list12_tail hn hu (Nat.lt_succ_self n)]

/-- Strict exposure and exact tie update, including all old ties. -/
theorem list12_update (ha : 1 < α) (hn : 3 ≤ n) (hh : 0 < h) (hu : h ≤ log n) :
    let a := orbit11Answer false n α h
    let b := list12QCost α h (n+1)
    let old := Orbit11Supports false n α h
    let new := Orbit11Supports false (n+1) α h
    (b < a → new = {n+1}) ∧ (a < b → new = old) ∧
      (a = b → new = insert (n+1) old) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro he
    ext s
    rw [list12_next ha hn hh hu,mem_singleton_iff]
    simp [he.not_le,he.le]
  · intro he
    ext s
    rw [list12_next ha hn hh hu]
    simp [he.not_le,he.le]
  · intro he
    ext s
    rw [list12_next ha hn hh hu,mem_insert_iff]
    simp [he,or_comm]

end Selection
