import Tri8Ray

noncomputable section
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace Selection

variable {e f g L x y : ℝ}

def min12Det (e f g : ℝ) := e*f+f*g+g*e
def min12Numer (e f g x y : ℝ) := e*(x+y)^2+f*x^2+g*y^2

theorem min12_det_pos (he : 0 < e) (hf : 0 < f) (hg : 0 < g) :
    0 < min12Det e f g := by unfold min12Det; positivity

theorem min12_schur_aux (e f g x y : ℝ) :
    let A := e*(x+y)+g*y
    let B := e*(x+y)+f*x
    2*A*y*min12Det e f g+2*B*x*min12Det e f g -
      (e*(A-B)^2+f*A^2+g*B^2) =
      min12Numer e f g x y * min12Det e f g := by
  dsimp only [min12Det,min12Numer]
  ring

set_option maxHeartbeats 600000 in
theorem min12_schur (he : 0 < e) (hf : 0 < f) (hg : 0 < g)
    (h : ∀ A B : ℝ, 2*A*y+2*B*x ≤ L+e*(A-B)^2+f*A^2+g*B^2) :
    min12Numer e f g x y ≤ L*min12Det e f g := by
  let d := min12Det e f g
  have hd : 0 < d := min12_det_pos he hf hg
  let A := e*(x+y)+g*y
  let B := e*(x+y)+f*x
  have hv := h (A/d) (B/d)
  have h1' : 2*A*y*d+2*B*x*d - (e*(A-B)^2+f*A^2+g*B^2) ≤ L*d*d := by
    calc
      _ = (2*(A/d)*y+2*(B/d)*x-(e*(A/d-B/d)^2+f*(A/d)^2+g*(B/d)^2))*d^2 := by
        have hn := hd.ne'
        field_simp
        ring
      _ ≤ L*d^2 := mul_le_mul_of_nonneg_right (by linarith only [hv]) (sq_nonneg _)
      _ = _ := by ring
  have h1 : 2*A*y*d+2*B*x*d - (e*(A-B)^2+f*A^2+g*B^2) =
      min12Numer e f g x y * d := min12_schur_aux e f g x y
  apply le_of_mul_le_mul_right _ hd
  change _ ≤ L*d*d
  exact h1.symm.trans_le h1'

end Selection
