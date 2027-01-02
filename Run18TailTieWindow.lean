import Run18TailTieCells

/-! Disjoint intervals centered at the predicted successive transitions. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P Q : ι → Fin (n+1) → ℝ} {J L : ι → Fin (n+1)}
variable {v w : Fin n → ℝ}
variable {e : ι → ℝ} {upper : Bool}

variable {a : ℝ} {d l : ℕ} {q : Fin (n+1) → ℝ} {S : Finset (Fin n)}

def tailtie18Mid (d : ℕ) := (rung18Next d+rung18Next (d+1))/2

def tailtie18Window (d : ℕ) := Ioo (tailtie18Mid (d-1)) (tailtie18Mid d)

theorem tailtie18_mid (d : ℕ) :
    rung18Next d < tailtie18Mid d ∧ tailtie18Mid d < rung18Next (d+1) := by
  have ht := tailtie18_lt (Nat.lt_succ_self d)
  unfold tailtie18Mid
  constructor <;> linarith only [ht]

theorem tailtie18_inside (hd : 0 < d) : rung18Next d ∈ tailtie18Window d := by
  refine ⟨?_,(tailtie18_mid d).1⟩
  simpa only [Nat.sub_add_cancel hd] using (tailtie18_mid (d-1)).2

theorem tailtie18_order (hl : d < l) (hx : x ∈ tailtie18Window d)
    (hy : y ∈ tailtie18Window l) : x < y := by
  have hm : Monotone tailtie18Mid := by
    intro i j h
    have ht : Monotone rung18Next := (show StrictMono rung18Next from
      fun _ _ h => tailtie18_lt h).monotone
    exact div_le_div_of_nonneg_right (add_le_add (ht h) (ht (Nat.add_le_add_right h _)))
      (by norm_num)
  exact hx.2.trans_le ((hm (show d ≤ l-1 by omega)).trans hy.1.le)

end Selection
