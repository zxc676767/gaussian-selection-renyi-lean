import Run18Envelope

/-! A layer test, expressed with counts and no optimization predicate. -/
noncomputable section
open Real Set
namespace Selection

variable {a h : ℝ} {n d : ℕ} [NeZero n]

theorem run18_tail (he : Run18Easy n a) :
    run18FastCount n a h ≤ n ∧ (run18FastDepth n a h).2 ≤ 1 := by
  by_cases hi : h ∈ Ioo 0 (log n)
  · have hd : Run18Direct n a h := ⟨hi,he⟩
    simp only [run18FastCount,run18FastDepth,if_pos hd,le_refl,and_self]
  have hd : ¬ Run18Direct n a h := fun w => hi w.1
  have hn := NeZero.pos n
  simp only [run18FastCount,run18FastDepth,if_neg hd,run18Number,run18Permanent,if_neg hi]
  split_ifs <;> omega

theorem run18_fast_number (ha : 1 < a) (n : ℕ) [NeZero n] (h : ℝ) :
    {p : Fin n → ℝ | Orbit11Opt true a h p}.ncard = run18FastCount n a h := by
  obtain ⟨he,hc⟩ := run18_fast_roster (n := n) (h := h) ha
  rw [←he,Set.ncard_coe_Finset,hc]

theorem run18_permanent_iff (ha : 1 < a) :
    (run18FastDepth n a h).2 ≤ d ↔ ∀ j ≥ d, Run18Ready n a h j := by
  have ht := (run18_fast_least (n := n) (h := h) ha).2
  exact ⟨fun hle j hj => ht.1 j (hle.trans hj),fun h => ht.2 h⟩

def Run18Check (n : ℕ) (a h : ℝ) (d : ℕ) :=
  h ∈ Ioo 0 (log n) → run18Tally n a h d = run18FastCount n a h

theorem run18_check_iff (ha : 1 < a) :
    Run18Check n a h d ↔ Run18Ready n a h d := by
  by_cases hh : h ∈ Ioo 0 (log n)
  · have ht : Upper17Complete n a h (upper17BinLimit n a h) := fun _ => upper17_roster ha hh le_rfl
    rw [Run18Check,←run18_fast_number ha n h,run18_interior_ready hh,
      run18_exact ha hh ht,run18_tally ha hh,run18_size_eq ha hh,upper17_size_iff ha hh]
    exact ⟨fun z => z hh,fun z _ => z⟩
  exact ⟨fun _ => run18_edge_ready ha hh d,fun _ hi => (hh hi).elim⟩

end Selection
