import Min12Grid

noncomputable section
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace Selection

/-- Three real registers, in the order E, T, O of the radial algorithm.
No moment, integral or transcendental evaluation is used in an update. -/
def min12Rec (A c : ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (1/2,c*scoreNormalConst,c*scoreNormalConst)
  | j+1 =>
    let z := min12Rec A c j
    let T := z.2.1*(A-c^2/2)/(j+1:ℝ)
    (z.1*A/(j+1:ℝ),T,(2*A*z.2.2+T)/(2*(j:ℝ)+3))

def min12Finite (N : ℕ) (A c : ℝ) :=
  ∑ j ∈ Finset.range N, ((min12Rec A c j).1/(2*(j:ℝ)+1) +
    (min12Rec A c j).2.2/(2*(j:ℝ)+2))

def min12Calc (a b : ℝ) :=
  min12Finite 160 (-(a^2)/4) (min12ξ a b)

def min12CalcProb (a b : ℝ) := 1/3 + (a*min12Calc a b+b*min12Calc b a)/(2*√π)

theorem min12_rec_exact (A c : ℝ) (j : ℕ) :
    min12Rec A c j = (min12Even A j,min12Source A c j,min12Odd A c j) := by
  induction j with
  | zero =>
    obtain ⟨he,ho,ht⟩ := min12_coeff_zero A c
    rw [min12Rec,he,ho,ht]
  | succ j ih =>
    obtain ⟨he,ht,ho⟩ := min12_coeff_next A c j
    rw [min12Rec,ih,he,ho,ht]

theorem min12_finite_exact (N : ℕ) (A c : ℝ) :
    min12Finite N A c = min12Integral N A c := by
  simp only [min12Finite,min12Integral,min12_rec_exact]

theorem min12_calc_exact (a b : ℝ) : min12CalcProb a b = min12Prob a b := by
  simp only [min12CalcProb,min12Calc,min12_finite_exact,min12Prob,min12Tab]

/-- Truncation guarantee for the finite arithmetic evaluation at the full
set of spatial nodes. Rounding errors in an implementation are separate. -/
theorem min12_calculation (i j : ℤ) (hi : i ∈ Icc (-16:ℤ) 107) (hj : j ∈ Icc (-16:ℤ) 207) :
    let x := min12Node i
    let y := min12Node j
    |min12A x y-min12CalcProb x (x+y)| ≤ 1/10^89 ∧
    |min12B x y-min12CalcProb (-x) y| ≤ 1/10^89 ∧
    |min12C x y-min12CalcProb (-(x+y)) (-y)| ≤ 1/10^89 := by
  simp only [min12_calc_exact]
  exact min12_grid i j hi hj

end Selection
