import Run18TailZoneDecision

/-! Compute the image of the full minimum set under support cardinality, including both sizes at a tie. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def trsupp18Sizes (n : ℕ) (u h : ℝ) :=
  {k : ℕ | ∃ p : Fin (n+1) → ℝ, Orbit11Opt false (1+u) h p ∧ (positiveSupport p).card = k}

theorem trsupp18_sizes {z : ℕ × ℕ} (hv : tailzone18Valid n (1+u) h z) :
    trsupp18Sizes n u h = {1+z.1,1+z.2} := by
  obtain ⟨_,_,⟨he,hc⟩|⟨_,ht⟩⟩ := hv
  · rw [he,Set.pair_eq_singleton]
    ext k
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ((hc.1 p).mp hp).2.2.support_card
    change k = 1+z.1 → _
    rintro rfl
    obtain ⟨p,hp,_⟩ := hc.2
    exact ⟨p,hp,((hc.1 p).mp hp).2.2.support_card⟩
  obtain ⟨hs,⟨p,hp,hp'⟩,⟨q,hq,hq'⟩⟩ := ht
  ext k
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact (hs v hv).imp (fun h => h.support_card) (fun h => h.support_card)
  change k = 1+z.1 ∨ k = 1+z.2 → _
  rintro (rfl | rfl)
  · exact ⟨p,hp,hp'.support_card⟩
  exact ⟨q,hq,hq'.support_card⟩

end Selection
