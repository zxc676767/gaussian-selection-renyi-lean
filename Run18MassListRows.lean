import Run18MassCostResult
import Run18MassCutResult
import Run18TwinInverseResult
import Fill15Final

/-! Rows in the explicit list. Right rows range over all feasible sizes and the left row occurs just at the least feasible size. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

open MeasureTheory ProbabilityTheory
variable {x y a b : ℝ} {f w : ℝ → ℝ}
variable {r j : ℕ} {p : Fin n → ℝ}

def MassList18Valid (n : ℕ) (h : ℝ) (right : Bool) (m : ℕ) :=
  0 < m ∧ m+1 ≤ n ∧ h ≤ log (1+(m:ℝ)) ∧ (if right then 0 < h else log m < h)

def masslist18M (right : Bool) (m : ℕ) (α h : ℝ) :=
  if right then masscut18R m α h else masscut18L m α h

def masslist18P (n : ℕ) (right : Bool) (m : ℕ) (α h : ℝ) :=
  let a := masslist18M right m α h
  if right then rankedMass n 1 m a ((1-a)/m) else rankedMass n m 1 ((1-a)/m) a

def masslist18C (right : Bool) (m : ℕ) (α h : ℝ) :=
  masscost18C m (masslist18M right m α h)

theorem masslist18_rows (hh : 0 < h) (right : Bool) :
    MassList18Valid n h right m ↔
      ⌈exp h⌉₊ ≤ m+1 ∧ m+1 ≤ n ∧ (right = true ∨ ⌈exp h⌉₊ = m+1) := by
  have h₀ : 1 < ⌈exp h⌉₊ := Nat.lt_ceil.mpr (by rw [Nat.cast_one]; exact Real.one_lt_exp_iff.mpr hh)
  have hu : h ≤ log (1+(m:ℝ)) ↔ ⌈exp h⌉₊ ≤ m+1 := by
    rw [le_log_iff_exp_le (by positivity),Nat.ceil_le,Nat.cast_add,Nat.cast_one,add_comm (m:ℝ)]
  rw [MassList18Valid,hu]
  cases right
  · simp only [Bool.false_eq_true,if_false,false_or]
    constructor
    · rintro ⟨hm,hn,hk,hl⟩
      have ht := Nat.lt_ceil.mpr ((log_lt_iff_lt_exp (Nat.cast_pos.mpr hm)).mp hl)
      exact ⟨hk,hn,by omega⟩
    rintro ⟨hk,hn,he⟩
    refine ⟨by omega,hn,hk,?_⟩
    exact (log_lt_iff_lt_exp (Nat.cast_pos.mpr (show 0 < m by omega))).mpr
      (Nat.lt_ceil.mp (by omega))
  rw [if_pos rfl]
  constructor
  · rintro ⟨_,hn,hk,_⟩
    exact ⟨hk,hn,Or.inl rfl⟩
  rintro ⟨hk,hn,_⟩
  exact ⟨by omega,hn,hk,hh⟩

end Selection
