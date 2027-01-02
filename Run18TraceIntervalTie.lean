import Run18TailZoneDecision

/-! Characterize transitions by the existence of two true minimizers of different support sizes. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def trint18Tie (n : ℕ) (u h : ℝ) :=
  ∃ p q : Fin (n+1) → ℝ, Orbit11Opt false (1+u) h p ∧ Orbit11Opt false (1+u) h q ∧
    (positiveSupport p).card ≠ (positiveSupport q).card

theorem trint18_tie {z : ℕ × ℕ} (hv : tailzone18Valid n (1+u) h z) :
    trint18Tie n u h ↔ z.1 ≠ z.2 := by
  obtain ⟨_,_,⟨he,hc⟩|⟨he,ht⟩⟩ := hv
  · constructor
    · rintro ⟨p,q,hp,hq,hd⟩
      exact (hd (((hc.1 p).mp hp).2.2.support_card.trans
        ((hc.1 q).mp hq).2.2.support_card.symm)).elim
    exact fun hn => (hn he.symm).elim
  obtain ⟨_,⟨p,hp,hs⟩,⟨q,hq,hv⟩⟩ := ht
  refine ⟨fun _ => by omega,fun _ => ⟨p,q,hp,hq,?_⟩⟩
  rw [hs.support_card,hv.support_card,he]
  omega

end Selection
