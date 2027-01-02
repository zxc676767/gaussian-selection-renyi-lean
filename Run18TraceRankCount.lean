import Run18TailZoneDecision

/-! Count a prefix of the ordered entropy cuts. The two counts differ only at an equality. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def trrank18Rows {N : ℕ} (H : Fin N → ℝ) (h : ℝ) : ℕ × ℕ :=
  (1+(Finset.univ.filter (fun j => H j < h)).card,
    1+(Finset.univ.filter (fun j => H j ≤ h)).card)

theorem trrank18_count {N : ℕ} (hl : l ≤ N) {p : Fin N → Prop} [DecidablePred p]
    (hp : ∀ j, p j ↔ j.val < l) :
    (Finset.univ.filter p).card = l := by
  rw [←Finset.card_range l]
  apply Finset.card_bij (fun j _ => j.val)
  · exact fun j hj => Finset.mem_range.mpr ((hp j).mp (Finset.mem_filter.mp hj).2)
  · exact fun _ _ _ _ e => Fin.ext e
  · intro i hi
    have ht := Finset.mem_range.mp hi
    let j : Fin N := ⟨i,ht.trans_le hl⟩
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hp j).mpr ht⟩,rfl⟩

end Selection
