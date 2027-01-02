import Run18RungCompare
import Run18TailUniformResult

/-! The derivative gap at the crossing is strictly positive even for nonadjacent follower counts. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def trcross18A (n l : ℕ) := (log l-log n)*2*tailtay18C

theorem trcross18_pos (hn : 0 < n) (hl : n < l) : 0 < trcross18A n l :=
  mul_pos (rung18_scale hn hl) tailunif18_pos

theorem trcross18_at (hn : 0 < n) (hl : 0 < l) :
    (log (rung18Cut n l/n))^2 * tailtay18C -
      (log (rung18Cut n l/l))^2 * tailtay18C = trcross18A n l := by
  have hc := (rung18_positive hn hl).ne'
  rw [log_div hc (Nat.cast_pos.mpr hn).ne',log_div hc (Nat.cast_pos.mpr hl).ne',
    rung18_log hn hl,trcross18A]
  ring

theorem trcross18_factor (hn : 0 < n) (hl : 0 < l) (hp : 0 < m) :
    tailtay18C*(m*(rung18P m n + 1)) - tailtay18C*(m*(rung18P m l + 1)) =
      trcross18A n l * m * (log m - log (rung18Cut n l)) := by
  rw [← mul_sub,← mul_sub,add_sub_add_right_eq_sub,rung18_factor hp hn hl,trcross18A]
  ring

end Selection
