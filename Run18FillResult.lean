import Run18FillClass

/-! All limiting minimizers, including the exact tie and the value. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {d r : ℕ} {p q : Fin d → ℝ} {m : ℝ} {s : Finset (Fin d)}

def fill18Family (d : ℕ) (m : ℝ) (r : ℕ) :=
  fill18Pad m '' {s : Finset (Fin d) | s.card = r}

def fill18Minima (d : ℕ) (m : ℝ) :=
  {p ∈ shiftpair18Set d m | IsMinOn shiftpair18Cost (shiftpair18Set d m) p}

theorem fill18_explicit [NeZero d] (hm : 0 < m) :
    fill18Minima d m = fill18Family d m (rung18Index d m) ∪
      {p ∈ fill18Family d m (rung18Index d m+1) |
        rung18Index d m < d ∧ m = rung18Next (rung18Index d m)} := by
  have hd := Nat.pos_of_ne_zero (NeZero.ne d)
  ext p
  rw [fill18Minima,mem_setOf_eq,fill18_iff hm]
  constructor
  · rintro ⟨s,hs,rfl⟩
    rcases (rung18_complete hd hm _).mp hs with he|⟨he,hl,ht⟩
    · exact Or.inl ⟨s,he,rfl⟩
    rw [he] at hl
    exact Or.inr ⟨⟨s,he,rfl⟩,hl,ht⟩
  rintro (⟨s,hs,rfl⟩|⟨⟨s,hs,rfl⟩,hl,ht⟩)
  · exact ⟨s,(rung18_complete hd hm _).mpr (Or.inl hs),rfl⟩
  change s.card = rung18Index d m+1 at hs
  exact ⟨s,(rung18_complete hd hm _).mpr (Or.inr ⟨hs,hs.trans_le hl,ht⟩),rfl⟩

theorem fill18_at [NeZero d] (hr : 0 < r) (hd : r < d) :
    fill18Minima d (rung18Next r) =
      fill18Family d (rung18Next r) r ∪ fill18Family d (rung18Next r) (r+1) := by
  have hm : 0 < rung18Next r := rung18_positive hr (Nat.succ_pos r)
  ext p
  rw [fill18Minima,mem_setOf_eq,fill18_iff hm]
  constructor
  · rintro ⟨s,hs,rfl⟩
    exact ((rung18_at hr hd _).mp hs).imp
      (fun h => ⟨s,h,rfl⟩) (fun h => ⟨s,h,rfl⟩)
  rintro (⟨s,h,rfl⟩|⟨s,h,rfl⟩)
  · exact ⟨s,(rung18_at hr hd _).mpr (Or.inl h),rfl⟩
  exact ⟨s,(rung18_at hr hd _).mpr (Or.inr h),rfl⟩

end Selection
