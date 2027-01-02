import Run18OrderCountResult

/-! Select a single table for all sufficiently small order excesses. Its entries are characterized by the two support sizes that coexist among global minimizers. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

open scoped Classical in
def rateevent18H (n : ℕ) (u : ℝ) : Fin (n-1) → ℝ :=
  if h : ∃ H, ordouter18Law n 1 u H then h.choose else 0

theorem rateevent18_table (n : ℕ) [NeZero n] :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ordouter18Law n 1 u (rateevent18H n u) := by
  filter_upwards [ordouter18_result n zero_lt_one] with u hu
  rw [rateevent18H,dif_pos hu]
  exact hu.choose_spec

theorem rateevent18_identify (n : ℕ) [NeZero n] :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ i : Fin (n-1), ∀ h : ℝ,
      (h ∈ Ioo 0 (log ↑(n+1 : ℕ)) ∧ i.val+2 ∈ trsupp18Sizes n u h ∧
        i.val+3 ∈ trsupp18Sizes n u h) ↔ h = rateevent18H n u i := by
  filter_upwards [rateevent18_table n] with u hu
  intro i h
  constructor
  · intro hh
    exact ordcount18_identify hu.1 i (hu.2.2 h hh.1) hh.2.1 hh.2.2
  rintro rfl
  have hi := ordcount18_inside hu i
  rw [ordcount18_rank hu.1 i (hu.2.2 _ hi)]
  exact ⟨hi,Or.inl rfl,Or.inr rfl⟩

end Selection
