import Run18MassBlockResult

/-! The new rows run from the larger of the entropy ceiling and k plus one to n. An additional left row is used exactly when the ceiling is larger than k. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory
variable {r j i : ℕ} {c v : ℝ} {right : Bool}
variable [NeZero n] [NeZero k]

omit [NeZero n] [NeZero k] in
theorem massfloor18_rows (hh : 0 < h) :
    MassBlock18List n k α h j c ↔
      (⌈exp h⌉₊ ≤ k ∧ j ∈ Orbit11Supports false k α h ∧ c = orbit11Answer false k α h) ∨
      (max ⌈exp h⌉₊ (k+1) ≤ j ∧ j ≤ n ∧
        (c = masslist18C true (j-1) α h ∨
          (j = ⌈exp h⌉₊ ∧ c = masslist18C false (j-1) α h))) := by
  unfold MassBlock18List
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨hk,t,m,hv,rfl,rfl⟩
    obtain ⟨hl,hu,he⟩ := (masslist18_rows hh t).mp hv
    refine ⟨max_le hl hk,hu,?_⟩
    rw [Nat.add_sub_cancel]
    cases t
    · exact Or.inr ⟨(he.resolve_left (by decide)).symm,rfl⟩
    exact Or.inl rfl
  rintro ⟨hl,hu,hc⟩
  obtain ⟨hl,hk⟩ := max_le_iff.mp hl
  have hj : j-1+1 = j := by omega
  refine ⟨hk,?_⟩
  rcases hc with hc|⟨he,hc⟩
  · refine ⟨true,j-1,(masslist18_rows hh true).mpr ?_,hj.symm,hc⟩
    rw [hj]
    exact ⟨hl,hu,Or.inl rfl⟩
  refine ⟨false,j-1,(masslist18_rows hh false).mpr ?_,hj.symm,hc⟩
  rw [hj]
  exact ⟨hl,hu,Or.inr he.symm⟩

end Selection
