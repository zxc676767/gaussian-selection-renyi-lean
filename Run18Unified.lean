import Run18Edges

/-! Total solution roster and depth for all entropies and all finite
dimensions. Outside the interior there is no root-search stage. -/
noncomputable section
open Real Set
open scoped Classical
namespace Selection

def run18Solver (n : ℕ) (a h : ℝ) (d : ℕ) : Finset (Fin n → ℝ) :=
  if h = 0 then Finset.univ.image (run18Atom n)
  else if h = log n then {run18Flat n}
  else if h ∈ Ioo 0 (log n) then upper17Roster n a h d
  else ∅

def run18DepthAll (n : ℕ) (a h : ℝ) :=
  if h ∈ Ioo 0 (log n) then run18First n a h else 0

def run18Permanent (n : ℕ) (a h : ℝ) :=
  if h ∈ Ioo 0 (log n) then run18Stable n a h else 0

def run18Number (n : ℕ) (a h : ℝ) :=
  if h = 0 then n
  else if h = log n then 1
  else if h ∈ Ioo 0 (log n) then run18Tally n a h (run18First n a h)
  else 0

variable {n : ℕ} [NeZero n] {a h : ℝ} {d : ℕ}

def Run18Ready (n : ℕ) [NeZero n] (a h : ℝ) (d : ℕ) :=
  (↑(run18Solver n a h d) : Set (Fin n → ℝ)) =
    {p : Fin n → ℝ | Orbit11Opt true a h p}

theorem run18_edge_ready (ha : 1 < a) (hh : h ∉ Ioo 0 (log n)) (d : ℕ) :
    Run18Ready n a h d := by
  unfold Run18Ready run18Solver
  by_cases hz : h = 0
  · subst h
    rw [if_pos rfl,run18_zero true ha]
    simp
  rw [if_neg hz]
  by_cases hl : h = log n
  · subst h
    rw [if_pos rfl,run18_flat true ha]
    simp
  have hf : h ∉ Icc 0 (log n) := fun hf =>
    hh ⟨lt_of_le_of_ne hf.1 (Ne.symm hz),lt_of_le_of_ne hf.2 hl⟩
  rw [if_neg hl,if_neg hh,run18_empty true ha hf]
  simp

theorem run18_interior_ready (hh : h ∈ Ioo 0 (log n)) :
    Run18Ready n a h d ↔ Upper17Complete n a h d := by
  rw [Run18Ready,run18Solver,if_neg hh.1.ne',if_neg hh.2.ne,if_pos hh,Set.ext_iff]
  rfl

theorem run18_all_ready (ha : 1 < a) :
    Run18Ready n a h (run18DepthAll n a h) ∧
    ∀ d ≥ run18Permanent n a h, Run18Ready n a h d := by
  by_cases hh : h ∈ Ioo 0 (log n)
  · rw [run18DepthAll,run18Permanent,if_pos hh,if_pos hh]
    obtain ⟨h1,h2⟩ := run18_least ha hh
    exact ⟨(run18_interior_ready hh).mpr h1.1.2,
      fun j hj => (run18_interior_ready hh).mpr (h2.1.2 j hj)⟩
  exact ⟨run18_edge_ready ha hh _,fun _ _ => run18_edge_ready ha hh _⟩

theorem run18_number (ha : 1 < a) :
    {p : Fin n → ℝ | Orbit11Opt true a h p}.ncard = run18Number n a h := by
  unfold run18Number
  by_cases hz : h = 0
  · subst h
    rw [if_pos rfl,run18_zero true ha,←image_univ,ncard_image_of_injective _
      (run18_atom_injective n),ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin]
  rw [if_neg hz]
  by_cases hl : h = log n
  · subst h
    rw [if_pos rfl,run18_flat true ha,ncard_singleton]
  rw [if_neg hl]
  by_cases hh : h ∈ Ioo 0 (log n)
  · rw [if_pos hh]
    exact (run18_first_count ha hh).1
  have hf : h ∉ Icc 0 (log n) := fun hf =>
    hh ⟨lt_of_le_of_ne hf.1 (Ne.symm hz),lt_of_le_of_ne hf.2 hl⟩
  rw [if_neg hh,run18_empty true ha hf,ncard_empty]

end Selection

