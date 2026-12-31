import Triad11Jet
import Triad11Inverse
import ShortMoment

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {u c : Fin n → ℝ} {β Λ x z : ℝ}

def triad11P3 (β q r : ℝ) := 2*β^2-3*β*(1-q)+1-3*q+3*q^2-r
def triad11P4 (β q r s : ℝ) :=
  (3*β-1+q)*triad11P3 β q r+(3*β-3+6*q)*((2*q-1)*q-r)-((3*q-2)*r-s)
def triad11P5 (β q r s t : ℝ) :=
  let A := (2*q-1)*q-r
  let B := (3*q-2)*r-s
  (4*β-1+q)*triad11P4 β q r s+A*triad11P3 β q r+
    (3*β-1+q)*((3*β-3+6*q)*A-B)+6*A^2+(3*β-3+6*q)*((4*q-1)*A-B)-
    (3*A*r+(3*q-2)*B-((4*q-3)*s-t))

theorem triad11_normM (hp : Law u) (c : Fin n → ℝ) (x : ℝ) :
    let M := gaussianM u c
    let J := gaussianJ u c
    deriv M x = (1-triad11Q J x)*M x^2 ∧
    deriv (deriv M) x = (2-3*triad11Q J x+triad11R J x)*M x^3 := by
  intro M J
  have hp1 := gaussianJ_pos hp c (-x)
  have hp2 := gaussianJ_deriv_pos hp c (-x)
  have hm : deriv M x = (1-triad11Q J x)*M x^2 := by
    unfold M J
    rw [(gaussianM_hasDerivAt hp (gaussianJ_twice hp c) x).deriv]
    unfold triad11Q triad11Jet gaussianM
    field_simp
    ring
  refine ⟨hm,?_⟩
  rw [gaussianM_second_formula hp]
  rw [hm]
  unfold M J triad11Q triad11R triad11Jet triad11J3 gaussianM
  field_simp
  ring

theorem triad11_normP (hp : Law u) (c : Fin n → ℝ) (β x : ℝ) :
    let M := gaussianM u c
    let J := gaussianJ u c
    triad11P β (M x) (deriv M x) (deriv (deriv M) x) =
      triad11P3 β (triad11Q J x) (triad11R J x) / M x := by
  intro M J
  obtain ⟨h1,h2⟩ := triad11_normM hp c x
  have hM : 0 < M x := gaussianM_pos hp c x
  rw [h1,h2,triad11P,triad11P3]
  field_simp
  ring

end Selection
