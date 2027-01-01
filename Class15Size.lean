import Class15Cut

noncomputable section
namespace Selection

open Classical in
def size15Set (α h : ℝ) : Finset ℕ :=
  insert 0 ((Finset.range (cap15Size+1)).filter
    (fun r => List12Third α h ∧ List12Win r α h 3))

theorem size15_ne (α h : ℝ) : (size15Set α h).Nonempty := by
  exact ⟨0,by simp [size15Set]⟩

def size15Last (α h : ℝ) := (size15Set α h).max' (size15_ne α h)

theorem size15_mem {r : ℕ} {α h : ℝ} :
    r ∈ size15Set α h ↔ r = 0 ∨ r ≤ cap15Size ∧ List12Third α h ∧ List12Win r α h 3 := by
  simp only [size15Set,Finset.mem_insert,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]

theorem size15_last (α h : ℝ) :
    size15Last α h = 0 ∨
    (3 ≤ size15Last α h ∧ size15Last α h ≤ cap15Size ∧
      List12Third α h ∧ List12Win (size15Last α h) α h 3) := by
  have ht : size15Last α h ∈ size15Set α h := Finset.max'_mem _ _
  rcases size15_mem.mp ht with e|hu
  · exact Or.inl e
  exact Or.inr ⟨hu.2.2.1.2.1,hu⟩

/-- At fixed order and entropy the ambient dimensions allowing three
distinct positive masses among global minimizers either form the empty
set, an initial interval starting at three, or the entire tail from three.
The top entry of the finite table denotes persistence in all dimensions. -/
theorem size15_classify {n : ℕ} [NeZero n] {α h : ℝ} (ha : 1 < α) :
    Orbit11Exception n α h ↔
    3 ≤ n ∧ (n ≤ size15Last α h ∨ size15Last α h = cap15Size) := by
  rw [cut15_iff ha]
  have hcap := cap15_three
  constructor
  · rintro ⟨ht,hw⟩
    have h3 := hw.1.2.1
    have hm : min n cap15Size ∈ size15Set α h :=
      size15_mem.mpr (Or.inr ⟨min_le_right _ _,ht,hw⟩)
    have hl : min n cap15Size ≤ size15Last α h := Finset.le_max' _ _ hm
    rcases size15_last α h with he|hs
    · omega
    have hu := hs.2.1
    omega
  rintro ⟨hn,hh⟩
  rcases size15_last α h with he|hs
  · omega
  exact ⟨hs.2.2.1,cut15_down hs.2.2.2 (le_min hn hcap) (by omega)⟩

end Selection
