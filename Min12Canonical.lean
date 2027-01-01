import Min12Restriction

noncomputable section
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace Selection

/-- These two weights convert three quadratic interpolation derivatives
into two value differences. They satisfy x U + y V = N identically. -/
def min12H (e f g x y : ℝ) :=
  let A := e*(x+y)+g*y
  let B := e*(x+y)+f*x
  A/x-B/y+(A-B)/(x+y)

def min12U (e f g x y : ℝ) := e*(x+y)+f*x+y*min12H e f g x y
def min12V (e f g x y : ℝ) := e*(x+y)+g*y-x*min12H e f g x y

theorem min12_canonical (e f g x y : ℝ) :
    x*min12U e f g x y + y*min12V e f g x y = min12Numer e f g x y := by
  unfold min12U min12V min12Numer
  ring

set_option maxHeartbeats 800000 in
theorem min12_interpolation (e f g : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (a b c : ℝ) :
    let r := (a-b)/x
    let s := (b-c)/y
    let w := (r-s)/(x+y)
    min12U e f g x y * (a-b) + min12V e f g x y * (b-c) =
      g*y^2*(r+x*w) + e*(x+y)^2*(r-x*w) + f*x^2*(s-y*w) := by
  dsimp only [min12U,min12V,min12H]
  have hn := add_pos hx hy
  field_simp
  ring

end Selection
