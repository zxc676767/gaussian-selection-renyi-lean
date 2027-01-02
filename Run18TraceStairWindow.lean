import Run18TailTieWindow

/-! A fixed compact positive interval contains all chosen transition witnesses for a given dimension. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def trstair18Box (n : ℕ) := Icc (tailtie18Mid 0) (tailtie18Mid n)

theorem trstair18_pos {m : ℝ} (hm : m ∈ trstair18Box n) : 0 < m := by
  have hz : rung18Next 0 = 0 := by simp [rung18Next,rung18Cut]
  rw [← hz]
  exact (tailtie18_mid 0).1.trans_le hm.1

theorem trstair18_mono : Monotone tailtie18Mid := by
  have ht : Monotone rung18Next := (show StrictMono rung18Next from
    fun _ _ h => tailtie18_lt h).monotone
  exact fun i j h => div_le_div_of_nonneg_right
    (add_le_add (ht h) (ht (Nat.add_le_add_right h _))) (by norm_num)

theorem trstair18_box (hl : l ≤ n) (hm : m ∈ tailtie18Window l) :
    m ∈ trstair18Box n :=
  ⟨(trstair18_mono (Nat.zero_le _)).trans hm.1.le,
    hm.2.le.trans (trstair18_mono hl)⟩

end Selection
