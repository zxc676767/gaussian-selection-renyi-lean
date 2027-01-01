import List12Support

/-! Exact updates after adding any number of labels above the base
dimension. Each added size is represented by a single fixed-angle cost. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {d n r : ℕ} {α h : ℝ}

def list12QCost (α h : ℝ) (r : ℕ) := orbit11Track 1 0 (r-1) α h (1/2)

theorem list12_tail (hn : 3 ≤ n) (hu : h ≤ log n) (hr : n < r) :
    list12Cost α h r = list12QCost α h r := by
  have he : ¬(r = 3 ∧ List12Third α h) := fun e => by omega
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hl := hu.trans (log_le_log hn' (by exact_mod_cast (show n ≤ r-1 by omega) :
    (n:ℝ) ≤ (↑(r-1):ℝ)))
  have ht := hu.trans_lt (log_lt_log hn' (by exact_mod_cast hr : (n:ℝ) < r))
  rw [list12Cost,if_neg he,list12Endpoints,if_neg ht.ne,if_neg (not_lt.mpr hl),list12QCost]

theorem list12_tail_slot (hn : 3 ≤ n) (hh : 0 < h) (hu : h ≤ log n)
    (hr : n < r) (hd : r ≤ d) : List12Slot d h r := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  exact ⟨by omega,hd,Or.inr ⟨hh,hu.trans_lt (log_lt_log hn' (by exact_mod_cast hr))⟩⟩

theorem List12Slot.change (S : List12Slot n h r) (hd : r ≤ d) :
    List12Slot d h r := ⟨S.1,hd,S.2.2⟩

variable [NeZero n] [NeZero d]

theorem list12_tail_test (ha : 1 < α) (hn : 3 ≤ n) (hh : 0 < h) (hu : h ≤ log n)
    (hd : n ≤ d) :
    List12Win d α h r ↔
    (List12Win n α h r ∧
      ∀ s, n < s → s ≤ d → orbit11Answer false n α h ≤ list12QCost α h s) ∨
    (n < r ∧ r ≤ d ∧ list12QCost α h r ≤ orbit11Answer false n α h ∧
      ∀ s, n < s → s ≤ d → list12QCost α h r ≤ list12QCost α h s) := by
  constructor
  · intro hw
    have hnext (s : ℕ) (hs : n < s) (hs' : s ≤ d) :
        list12Cost α h r ≤ list12QCost α h s :=
      (hw.2 s (list12_tail_slot hn hh hu hs hs')).trans_eq (list12_tail hn hu hs)
    rcases le_or_gt r n with hr|hr
    · have hprev : List12Win n α h r :=
        ⟨hw.1.change hr,fun s S => hw.2 s (S.change (S.2.1.trans hd))⟩
      exact Or.inl ⟨hprev,fun s h h' => (hprev.value ha).symm.trans_le (hnext s h h')⟩
    have he := list12_tail (α := α) hn hu hr
    exact Or.inr ⟨hr,hw.1.2.1,he.symm.trans_le ((hw.value ha).trans_le
      (orbit11_min_mono ha ⟨hh.le,hu⟩ hd)),fun s h h' => he.symm.trans_le (hnext s h h')⟩
  rintro (⟨hw,hnext⟩|⟨hr,hr',hb,hnext⟩)
  · refine ⟨hw.1.change (hw.1.2.1.trans hd),?_⟩
    intro s S
    rcases le_or_gt s n with hs|hs
    · exact hw.2 s (S.change hs)
    exact (hw.value ha).trans_le ((hnext s hs S.2.1).trans_eq (list12_tail hn hu hs).symm)
  refine ⟨list12_tail_slot hn hh hu hr hr',?_⟩
  intro s S
  rw [list12_tail hn hu hr]
  rcases le_or_gt s n with hs|hs
  · exact hb.trans ((S.change hs).bound ha)
  exact (hnext s hs S.2.1).trans_eq (list12_tail hn hu hs).symm

end Selection
