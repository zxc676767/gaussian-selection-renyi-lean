import Run18Collision

/-! Refining a complete layer by an integer factor preserves completeness.
A single layer suffices exactly when every row has at most one winner. -/
noncomputable section
open Real Set
open scoped Classical
namespace Selection

variable {n d t : ℕ} [NeZero n] {a h : ℝ}

theorem run18_div (ht : 0 < t) (d : ℕ) (u : ℝ) :
    run18Index (d*t) u / t = run18Index d u := by
  have ht' : (0:ℝ) < t := Nat.cast_pos.mpr ht
  rw [run18Index,run18Index,← Nat.floor_div_nat,Nat.cast_mul,← mul_assoc,
    mul_div_cancel_right₀ _ ht'.ne']

theorem run18_refine (ha : 1 < a) (hh : h ∈ Ioo 0 (log n))
    (hd : 0 < d) (ht : 0 < t) (hc : Upper17Complete n a h d) :
    Upper17Complete n a h (d*t) := by
  apply (run18_collision_iff ha hh (Nat.mul_pos hd ht)).mpr
  intro k l hr u hu v hv he
  apply run18_no_collision ha hh hc k l hr hu hv
  rw [← run18_div ht d u,← run18_div ht d v,he]

theorem run18_one_iff (ha : 1 < a) (hh : h ∈ Ioo 0 (log n)) :
    Upper17Complete n a h 1 ↔
      ∀ k l, (k,l) ∈ fill15UpperRows n h → (run18Roots n k l (n-(k+l)) a h).Subsingleton := by
  rw [run18_collision_iff ha hh (by decide : 0 < (1:ℕ))]
  constructor
  · intro hs k l hr u hu v hv
    have h₁ := Finset.mem_range.mp (Finset.mem_filter.mp
      (run18_root_bin ha hh hr (by decide : 0 < (1:ℕ)) hu)).1
    have h₂ := Finset.mem_range.mp (Finset.mem_filter.mp
      (run18_root_bin ha hh hr (by decide : 0 < (1:ℕ)) hv)).1
    exact hs k l hr hu hv (by omega)
  intro hs k l hr _ hu _ hv _
  exact hs k l hr hu hv

theorem run18_one (ha : 1 < a) (hh : h ∈ Ioo 0 (log n)) (hc : Upper17Complete n a h 1) :
    run18First n a h = 1 ∧ run18Stable n a h = 1 := by
  obtain ⟨hf,ht⟩ := run18_least ha hh
  refine ⟨le_antisymm (hf.2 ⟨by decide,hc⟩) hf.1.1,
    le_antisymm (ht.2 ⟨by decide,?_⟩) ht.1.1⟩
  intro j hj
  simpa only [one_mul] using run18_refine ha hh (by decide) (show 0 < j from hj) hc

end Selection

