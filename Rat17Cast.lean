import Rat17Gauss
import Half17Fill

noncomputable section
open Finset
namespace Selection

/-- Rational arithmetic only. Precision is set by the two finite
polynomials and the rational normalizing constant. -/
def rat17C : ℚ := 398942280401432677939946059934381868475858631164934657665925/10^60
def rat17F (x : ℚ) := rat17C * ∑ n ∈ range 672, (-(x^2)/2)^n/(n.factorial:ℚ)
def rat17P (x : ℚ) :=
  1/2 + x*(rat17C * ∑ n ∈ range 672, ((-(x^2)/2)^n/(n.factorial:ℚ))/((2*n:ℕ)+1:ℚ))
def rat17T (k i : ℕ) : ℚ := (k:ℚ)-14+1/2+(quad17U i:ℚ)/quad17B
def rat17Q (i : ℕ) : ℚ := (quad17V i:ℚ)/quad17B
def rat17K (k i : ℕ) : ℚ :=
  let t := rat17T k i
  rat17Q i * (rat17F t * (t + rat17F t / rat17P t))

theorem rat17_cast_const : (rat17C:ℝ) = rat17Const := by
  unfold rat17C rat17Const
  push_cast
  rfl

theorem rat17_cast_f (x : ℚ) : (rat17F x:ℝ) = rat17Pdf x := by
  unfold rat17F rat17Pdf tri8Trunc
  push_cast
  rw [rat17_cast_const]

theorem rat17_cast_p (x : ℚ) : (rat17P x:ℝ) = rat17Cdf x := by
  unfold rat17P rat17Cdf tri8Poly
  push_cast
  rw [rat17_cast_const]

theorem rat17_cast_t (k i : ℕ) : (rat17T k i:ℝ) = dot17T k i := by
  unfold rat17T dot17T quad17Point quad17Step quad17X
  push_cast
  rfl

theorem rat17_cast_q (i : ℕ) : (rat17Q i:ℝ) = quad17W i := by
  unfold rat17Q quad17W
  push_cast
  rfl

def Rat17Close (q : ℚ) (z : ℕ) : Prop :=
  |q-(z:ℚ)/10^36| ≤ 3/(4*10^36)

theorem rat17_close {q : ℚ} {z : ℕ} (h : Rat17Close q z) {p : ℝ}
    (he : |p-(q:ℝ)| ≤ 1/10^54) : |p-dot17Factor z| ≤ 1/10^36 := by
  have h' : |(q:ℝ)-dot17Factor z| ≤ 3/(4*10^36) := by
    unfold Rat17Close at h
    unfold dot17Factor
    have hq := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at hq
    exact hq
  exact (abs_sub_le p (q:ℝ) _).trans ((add_le_add he h').trans (by norm_num))

end Selection
