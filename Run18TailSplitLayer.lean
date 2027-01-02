import Run18TailSplitCount
import Run18Single

/-! At every complete layer the single surviving row counts all optimal parameters, including possible ties. -/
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

variable {c : ℕ}

theorem tailsplit18_row (hs : ∀ p : Fin (c+1+1) → ℝ, Orbit11Opt true a h p →
      tailsplit18Shape p) :
    ∀ p : Fin (c+1+1) → ℝ, Orbit11Opt true a h p →
      Orbit11Pattern p 1 1 (c+1+1-(1+1)) := by
  intro p hp
  rw [show c+1+1-(1+1) = c by omega]
  exact Or.inr (hs p hp)

theorem tailsplit18_layer (hc : 1 ≤ c) (ha : 1 < a) (hh : h ∈ Ioo 0 (log 2))
    (hs : ∀ p : Fin (c+1+1) → ℝ, Orbit11Opt true a h p → tailsplit18Shape p)
    (hd : Upper17Complete (c+1+1) a h d) :
    (tailsplit18Roots c a h).ncard = run18Weight (c+1+1) 1 1 a h d := by
  have hn := lowends18_entropy (show 3 ≤ c+1+1 by omega) hh
  have he := run18_single_row ha hn (tailsplit18_row hs) hd
  rw [Nat.choose_one_right,Nat.add_sub_cancel,Nat.choose_one_right] at he
  exact Nat.eq_of_mul_eq_mul_left (by positivity)
    ((tailsplit18_count hc ha hh hs).2.2.symm.trans he)

theorem tailsplit18_weight (hc : 1 ≤ c) (ha : 1 < a) (hh : h ∈ Ioo 0 (log 2))
    (hs : ∀ p : Fin (c+1+1) → ℝ, Orbit11Opt true a h p → tailsplit18Shape p) :
    (tailsplit18Roots c a h).ncard =
      run18Weight (c+1+1) 1 1 a h (run18First (c+1+1) a h) := by
  have hn := lowends18_entropy (show 3 ≤ c+1+1 by omega) hh
  exact tailsplit18_layer hc ha hh hs (run18_least ha hn).1.1.2

end Selection
