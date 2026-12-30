import Wr9Terminal
import Wr9Transfer
import Wr9Zeros

noncomputable section
open Set
namespace Selection

theorem wr9_direction : Cross9Up wr9F0 := by
  have h2 : Cross9Up wr9F2 := by
    intro x y hxy hx
    rcases lt_or_ge (1000*millsV y) 400 with hh|hh
    · exact wr9_transfer_2 hxy hx (wr9_G_jump hh)
    exact wr9_large y hh
  have h1 : Cross9Up wr9F1 := by
    intro x y hxy hx
    exact wr9_transfer_1 hxy hx (fun _ _ h _ => h2 h)
  intro x y hxy hx
  exact wr9_transfer_0 hxy hx (fun _ _ h _ => h1 h)

theorem lemma215_second (a b c : ℝ) :
    {u : ℝ | 0 < u ∧ millsCoordinateR u + a + b*u + c*millsCoordinateQ u = 0}.encard ≤ 4 :=
  wr9_zero_count wr9_direction a b c

theorem lemma215 :
    (∀ u : ℝ, 0 < u → 0 < deriv (deriv millsCoordinateQ) u) ∧
    (∀ a b c : ℝ,
      {u : ℝ | 0 < u ∧ millsCoordinateR u + a + b*u + c*millsCoordinateQ u = 0}.encard ≤ 4) :=
  ⟨fun _ h => lemma215_first h,lemma215_second⟩

end Selection
