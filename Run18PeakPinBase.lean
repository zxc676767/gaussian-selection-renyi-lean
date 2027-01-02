import Run18OrderSplitResult

/-! Existence predicates for the two possible maximizing shapes, without imposing exclusivity at a transition. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {c : ℕ}

def peakpin18Flat (c : ℕ) (u h : ℝ) :=
  ∃ p : Fin (c+1+1) → ℝ, Orbit11Opt true (1+u) h p ∧ TwoPattern p 1 (c+1)

def peakpin18Split (c : ℕ) (u h : ℝ) :=
  ∃ p : Fin (c+1+1) → ℝ, Orbit11Opt true (1+u) h p ∧ tailsplit18Shape p

theorem peakpin18_positive (hc : 1 ≤ c) : 0 < splitgain18Threshold c := by
  have h1 : 1 ≤ (c:ℝ) := by exact_mod_cast hc
  exact lt_of_lt_of_le (by positivity) (splitgain18_admissible h1)

theorem peakpin18_exists (hc : 1 ≤ c) (hu : 0 < u) (hh : h ∈ Ioc 0 (log 2)) :
    peakpin18Flat c u h ∨ peakpin18Split c u h := by
  have ha := lt_add_of_pos_right (1:ℝ) hu
  obtain ⟨p,hp⟩ := orbit12_achieved true ha (Ioo_subset_Icc_self (ordmax18_domain hc hh))
  rcases ordmax18_options hc ha hh hp with H|H
  · exact Or.inl ⟨p,hp,H⟩
  exact Or.inr ⟨p,hp,H⟩

end Selection
