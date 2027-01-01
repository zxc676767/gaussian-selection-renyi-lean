import Rat17Weight
import Rat17Cast

noncomputable section
namespace Selection

theorem rat17_cast_k (k i : ℕ) :
    (rat17K k i:ℝ) = quad17W i*rat17D (dot17T k i) := by
  dsimp only [rat17K]
  push_cast
  rw [rat17_cast_q,rat17_cast_f,rat17_cast_p,rat17_cast_t]
  rfl

/-- Rational tests on the weights and at a shifted column. The slack
in Rat17Close pays for all analytic errors. -/
def Rat17Weights (w : Dot17Vector) : Prop :=
  ∀ k < 28, ∀ i < 64, w k i ≤ 20*10^36 ∧ Rat17Close (rat17K k i) (w k i)

def Rat17Column (u : Dot17Vector) (a : ℚ) : Prop :=
  ∀ k < 14, ∀ i < 64, u k i ≤ 10^36 ∧
    Rat17Close (rat17P (rat17T k i+a)) (u k i)

theorem rat17_weights {w : Dot17Vector} (h : Rat17Weights w) : Dot17Weights w := by
  intro k hk i hi
  obtain ⟨h1,h2⟩ := h k hk i hi
  constructor
  · rw [dot17Factor,div_le_iff₀ (by norm_num)]
    exact_mod_cast h1
  apply rat17_close h2
  rw [rat17_cast_k]
  exact rat17_w hk hi

theorem rat17_column {u : Dot17Vector} {a : ℚ} (ha : |(a:ℝ)| ≤ 5)
    (h : Rat17Column u a) : Half17Phi u a := by
  intro k hk i hi
  obtain ⟨h1,h2⟩ := h k hk i hi
  constructor
  · rw [dot17Factor,div_le_iff₀ (by norm_num),one_mul]
    exact_mod_cast h1
  apply rat17_close h2
  rw [rat17_cast_p,Rat.cast_add,rat17_cast_t]
  have he : |dot17T k i+(a:ℝ)| ≤ 20 :=
    (abs_add_le _ _).trans ((add_le_add (rat17_point (by omega : k < 28) hi) ha).trans
      (by norm_num))
  exact (rat17_cdf he).trans (by norm_num)

end Selection
