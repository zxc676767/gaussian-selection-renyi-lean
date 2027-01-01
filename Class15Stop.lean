import Class15All

noncomputable section
namespace Selection

/- The extra index D+1 records a cost that is never beaten inside the
finite range. Equal costs do not count as improvements. -/
open Classical in
def band15Set (D : ℕ) (α h : ℝ) (r : ℕ) : Finset ℕ :=
  insert (D+1) ((Finset.range (D+1)).filter
    (fun s => List12Slot D h s ∧ list12Cost α h s < list12Cost α h r))

theorem band15_ne (D : ℕ) (α h : ℝ) (r : ℕ) : (band15Set D α h r).Nonempty :=
  ⟨D+1,by simp [band15Set]⟩

def band15Stop (D : ℕ) (α h : ℝ) (r : ℕ) :=
  (band15Set D α h r).min' (band15_ne D α h r)

variable {n D r s : ℕ} {α h : ℝ}

theorem band15_mem :
    s ∈ band15Set D α h r ↔ s = D+1 ∨
      List12Slot D h s ∧ list12Cost α h s < list12Cost α h r := by
  simp only [band15Set,Finset.mem_insert,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]
  exact or_congr Iff.rfl ⟨fun t => t.2,fun t => ⟨t.1.2.1,t⟩⟩

theorem band15_iff (hle : n ≤ D) :
    List12Win n α h r ↔ List12Slot D h r ∧ r ≤ n ∧ n < band15Stop D α h r := by
  constructor
  · intro w
    refine ⟨⟨w.1.1,w.1.2.1.trans hle,w.1.2.2⟩,w.1.2.1,?_⟩
    have hx : band15Stop D α h r ∈ band15Set D α h r := Finset.min'_mem _ _
    rcases band15_mem.mp hx with ht|⟨hs,ht⟩
    · omega
    exact lt_of_not_ge fun hc => ht.not_le (w.2 _ ⟨hs.1,hc,hs.2.2⟩)
  rintro ⟨t,hr,hc⟩
  refine ⟨⟨t.1,hr,t.2.2⟩,fun s hs => le_of_not_gt (fun ht => ?_)⟩
  have hx : s ∈ band15Set D α h r :=
    band15_mem.mpr (Or.inr ⟨⟨hs.1,hs.2.1.trans hle,hs.2.2⟩,ht⟩)
  exact hc.not_le ((Finset.min'_le _ _ hx).trans hs.2.1)

def Band15 (α h : ℝ) (r n : ℕ) : Prop :=
  let D := band15Cap α h
  List12Slot D h r ∧ r ≤ n ∧ (n < band15Stop D α h r ∨ D < band15Stop D α h r)

variable [NeZero n]

theorem band15_decide (ha : 1 < α) : List12Win n α h r ↔ Band15 α h r n := by
  rw [band15_win ha,band15_iff (min_le_right _ (band15Cap α h))]
  unfold Band15
  simp only [le_min_iff,min_lt_iff]
  exact and_congr_right fun t => ⟨fun j => ⟨j.1.1,j.2⟩,fun j => ⟨⟨j.1,t.2.1⟩,j.2⟩⟩

theorem band15_support (ha : 1 < α) :
    (∃ p : Fin n → ℝ, Orbit11Opt false α h p ∧ (positiveSupport p).card = r) ↔
    Band15 α h r n := (list12_win_iff ha).symm.trans (band15_decide ha)

theorem band15_law {p : Fin n → ℝ} (ha : 1 < α) (hp : Law p) (he : entropy α p = h) :
    IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p ↔
    Band15 α h (positiveSupport p).card n ∧
      gaussianWidth p = list12Cost α h (positiveSupport p).card := by
  rw [list12_test ha hp he,band15_decide ha]

end Selection