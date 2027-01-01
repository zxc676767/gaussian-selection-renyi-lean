import Jump18Cap

/-! A zero return certifies absence in *all* finite dimensions. -/
noncomputable section
open Real Set
namespace Selection

open scoped Classical in
def jump18First (strict : Bool) (a α : ℝ) : ℕ :=
  if h : (jump18Roster strict a α).Nonempty
  then (jump18Roster strict a α).min' h + 1 else 0

def Jump18Dims (strict : Bool) (α : ℝ) : Set ℕ :=
  {i | Jump18Reversal strict (i+1) α}

variable {a α : ℝ}

theorem jump18_first (strict : Bool) (ha : 1 < a) (hh : a ≤ α) :
    (jump18First strict a α = 0 ∧ ∀ i, ¬ Jump18Reversal strict (i+1) α) ∨
    ∃ i, jump18First strict a α = i+1 ∧ i+1 ≤ cut18Dim a ∧
      i+1 ≤ jump18Cap a ∧ IsLeast (Jump18Dims strict α) i := by
  classical
  let s := jump18Roster strict a α
  by_cases h : s.Nonempty
  · let i := s.min' h
    have hi : i ∈ s := Finset.min'_mem _ _
    obtain ⟨hb,hr⟩ := (jump18_roster_iff strict ha hh _).mp hi
    have hmin : IsLeast (Jump18Dims strict α) i := by
      refine ⟨hr,?_⟩
      intro j hj
      obtain ⟨k,hk,hj'⟩ := jump18_hit strict ha hh (show Jump18Reversal strict (j+1) α from hj)
      exact (Finset.min'_le s k hk).trans (Nat.le_of_succ_le_succ hj')
    obtain ⟨k,hk,_⟩ := jump18_witness strict ha hh hr
    obtain ⟨hc,hk'⟩ := (jump18_search_iff strict ha hh k).mp hk
    refine Or.inr ⟨i,?_,(Nat.succ_le_succ (hmin.2 (show k ∈ Jump18Dims strict α from hk'))).trans hc,
      hb,hmin⟩
    exact dif_pos h
  refine Or.inl ⟨dif_neg h,?_⟩
  intro i hi
  obtain ⟨k,hk,_⟩ := jump18_hit strict ha hh hi
  exact h ⟨k,hk⟩

end Selection

