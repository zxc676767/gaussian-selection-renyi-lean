import Run18PeakBoundaryResult

/-! Counting the equal-tail winners independently of the possible presence of other maximizers. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def peaktie18Flat (c : ℕ) (u h : ℝ) :=
  {p : Fin (c+1+1) → ℝ | Orbit11Opt true (1+u) h p ∧ TwoPattern p 1 (c+1)}

theorem peaktie18_flat (hu : 0 < u) (hf : peakpin18Flat c u h) :
    peaktie18Flat c u h = range (full18Law (c+1+1) (1+u) h) ∧
      (peaktie18Flat c u h).ncard = c+1+1 := by
  obtain ⟨q,hq,ht⟩ := hf
  have hn : 1 < c+1+1 := by omega
  have ha := lt_add_of_pos_right (1:ℝ) hu
  obtain ⟨hl,_,i,hi⟩ := full18_model ha hq.1 hq.2.1 ht hn
  have hs : peaktie18Flat c u h = range (full18Law (c+1+1) (1+u) h) := by
    ext p
    constructor
    · rintro ⟨hp,hp'⟩
      obtain ⟨j,hj⟩ := (full18_model ha hp.1 hp.2.1 hp' hn).2.2
      exact ⟨j,hj.symm⟩
    rintro ⟨j,rfl⟩
    rw [full18_swap (c+1+1) (1+u) h i j,←hi]
    exact ⟨tail18_permute hq _,ht.perm _⟩
  refine ⟨hs,?_⟩
  rw [hs,←image_univ,ncard_image_of_injective _ (full18_injective hn hl),ncard_univ,
    Nat.card_eq_fintype_card,Fintype.card_fin]

end Selection
