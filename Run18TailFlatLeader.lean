import Run18TailMassLeader
import TwoLevelFinite

/-! Below log 2 every largest coordinate is strictly above one half. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P Q : ι → Fin (n+1) → ℝ} {J L : ι → Fin (n+1)}
variable {v w : Fin n → ℝ}
variable {e : ι → ℝ} {upper : Bool}

variable {a : ℝ} {d l : ℕ} {q : Fin (n+1) → ℝ} {S : Finset (Fin n)}

theorem tailflat18_head (hp : Law p) (ha : 1 < a) (he : entropy a p = h)
    (hh : h < log 2) (hj : ∀ k, p k ≤ p j) :
    1/2 < p j ∧ ∀ k, k ≠ j → p k < p j := by
  have hl := (bandtest18_max hp ha he (tailmass18_pos hp hj) hj).1
  have he' := exp_lt_exp.mpr (neg_lt_neg hh)
  rw [exp_neg,exp_log (by norm_num : (0:ℝ) < 2)] at he'
  have ht : 1/2 < p j := by simpa only [one_div] using he'.trans_le hl
  exact ⟨ht,fun k hk => (tailmass18_each hp hk).trans_lt (by linarith only [ht])⟩

theorem tailflat18_top (ht : TwoMass p d l x y) (hd : 0 < d)
    (hj : ∀ k, p k ≤ p j) : p j = x := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (ht.2.2.1.symm ▸ hd :
    0 < (massClass p x).card)
  have hl : x ≤ p j := (mem_massClass.mp hi).symm.trans_le (hj i)
  rcases ht.2.2.2.2 j with h|h|h
  · exact h
  · exact (ht.2.1.not_le (hl.trans_eq h)).elim
  exact (ht.px.not_le (hl.trans_eq h)).elim

end Selection
