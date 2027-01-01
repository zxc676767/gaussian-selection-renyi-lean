import Quad17Final
import Bound17Def

noncomputable section
namespace Selection

/-- A finite sum over explicit real samples, with no integral to
approximate other than evaluating the Gaussian CDF itself. -/
def Bound17Sample (p : ℕ) (a b : ℝ) : Prop :=
  |10^28*quad17Approx a b - (p:ℝ)| ≤ 3/2

def Bound17Samples (v : Bound17Triple) (x y : ℝ) : Prop :=
  Bound17Sample v.1 x (x+y) ∧ Bound17Sample v.2.1 (-x) y ∧
    Bound17Sample v.2.2 (-(x+y)) (-y)

theorem bound17_box {p : ℕ} {a b : ℝ} (h : Bound17Sample p a b) :
    (bound17Box p).Valid (d17g a b) := by
  have he := abs_le.mp (quad17_approx a b)
  have ht := abs_le.mp h
  simp only [Ball12.Valid,bound17Box,ball12S,Int.cast_mul,Int.cast_natCast,Int.cast_pow,
    Int.cast_ofNat,abs_le]
  constructor <;> linarith only [he,ht]

end Selection
