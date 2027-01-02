import Run18MassBlockFull

/-! Replace every smaller support by the exact lower-dimensional answer while retaining each tied support. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {r j i : ℕ} {c v : ℝ} {right : Bool}

def MassBlock18List (n k : ℕ) (α h : ℝ) (j : ℕ) (c : ℝ) :=
  (⌈exp h⌉₊ ≤ k ∧ j ∈ Orbit11Supports false k α h ∧ c = orbit11Answer false k α h) ∨
    (k < j ∧ MassBlock18Full n α h j c)

def MassBlock18Win (n k : ℕ) (α h : ℝ) (j : ℕ) :=
  ∃ c, MassBlock18List n k α h j c ∧ ∀ i v, MassBlock18List n k α h i v → c ≤ v

theorem massblock18_slot (hh : 0 < h) (hv : MassBlock18Full n α h j c) :
    ⌈exp h⌉₊ ≤ j ∧ j ≤ n := by
  obtain ⟨t,m,ht,rfl,_⟩ := hv
  exact ⟨((masslist18_rows hh t).mp ht).1,ht.2.1⟩

variable [NeZero n]

theorem massblock18_exists (ha : 1 < α) (hh : 0 < h) (hs : ⌈exp h⌉₊ ≤ n) :
    ∃ i, i ∈ Orbit11Supports false n α h := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hu : h ≤ log n := (le_log_iff_exp_le hn).mpr (Nat.ceil_le.mp hs)
  obtain ⟨p,hp⟩ := orbit11_min_achieved (n:=n) ha ⟨hh.le,hu⟩
  exact ⟨_,(orbit11_supports_iff ha).mpr ⟨p,hp,rfl⟩⟩

variable [NeZero k]

omit [NeZero n] in
theorem massblock18_in (ha : 1 < α) (hh : 0 < h) (hk : k ≤ n)
    (hc : MassBlock18List n k α h j c) : MassBlock18Full n α h j c := by
  rcases hc with ⟨_,hj,rfl⟩|⟨_,hf⟩
  · have he := (massblock18_exact ha hh).mp hj
    exact massblock18_transfer he ((massblock18_slot hh he).2.trans hk)
  exact hf

theorem massblock18_pad (ha : 1 < α) (hh : 0 < h) (hk : k ≤ n) (hs : ⌈exp h⌉₊ ≤ k) :
    orbit11Answer false n α h ≤ orbit11Answer false k α h := by
  obtain ⟨i,hi⟩ := massblock18_exists ha hh hs
  exact massblock18_le ha (massblock18_in (j:=i) ha hh hk (Or.inl ⟨hs,hi,rfl⟩))

end Selection
