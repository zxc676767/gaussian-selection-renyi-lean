import Nat12RowStep

noncomputable section
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace Selection

def nat12Sum (s : Nat12State) (C : ℝ) :=
  ((s.ep:ℝ)-(s.em:ℝ)) + ((s.op:ℝ)-(s.om:ℝ))*C

def nat12End (s : Nat12State) (C : ℝ) :=
  ((s.hp:ℝ)-(s.hm:ℝ)) + ((s.kp:ℝ)-(s.km:ℝ))*C

set_option maxHeartbeats 1000000 in
theorem nat12_update (D a b j : ℕ) (s : Nat12State) (C : ℝ) :
    let d := D*(2*(j:ℝ)+1)*(2*(j:ℝ)+2)
    nat12Sum (nat12Step D a b j s) C = d*nat12Sum s C+
      (-1:ℝ)^j*((j+1:ℝ)*s.f+(s.h:ℝ)*C) ∧
    nat12End (nat12Step D a b j s) C = d*nat12End s C+
      (-1:ℝ)^j*((2*(j:ℝ)+1)*((j+1:ℝ)*s.f)+(2*(j:ℝ)+2)*(s.h:ℝ)*C) := by
  rw [nat12_sign]
  by_cases h : j%2 = 0 <;> simp [nat12Step,nat12Sum,nat12End,h] <;>
    constructor <;> ring

variable {D a b : ℕ} {A c : ℝ}

set_option maxHeartbeats 1200000 in
theorem nat12_digits (ha : (D:ℝ)*A = -(a:ℝ))
    (hb : (D:ℝ)*(A-c^2/2) = -(b:ℝ)) (j : ℕ) :
    let s := nat12Run D a b j
    let C := c*scoreNormalConst
    (nat12Den D (j+1):ℝ)*(min12Even A j/(2*(j:ℝ)+1)+min12Odd A c j/(2*(j:ℝ)+2)) =
      (-1:ℝ)^j*((j+1:ℝ)*s.f+(s.h:ℝ)*C) ∧
    (nat12Den D (j+1):ℝ)*(min12Even A j+min12Odd A c j) =
      (-1:ℝ)^j*((2*(j:ℝ)+1)*((j+1:ℝ)*s.f)+(2*(j:ℝ)+2)*(s.h:ℝ)*C) := by
  obtain ⟨he,_,ho⟩ := nat12_row ha hb j
  have h₁ : (nat12Den D (j+1):ℝ)*(min12Even A j/(2*(j:ℝ)+1)) =
      (-1:ℝ)^j*(j+1:ℝ)*(nat12Run D a b j).f := by
    rw [nat12_sum_den,←mul_div_assoc,div_eq_iff (by positivity)]
    linear_combination (j+1:ℝ)*he
  have h₂ : (nat12Den D (j+1):ℝ)*(min12Odd A c j/(2*(j:ℝ)+2)) =
      (-1:ℝ)^j*c*scoreNormalConst*(nat12Run D a b j).h := by
    rw [nat12_sum_den,←mul_div_assoc,div_eq_iff (by positivity)]
    linear_combination (2*(j:ℝ)+2)*ho
  dsimp only
  constructor
  · rw [mul_add,h₁,h₂]
    ring
  rw [nat12_sum_den]
  linear_combination (j+1:ℝ)*he+(2*(j:ℝ)+2)*ho

end Selection
