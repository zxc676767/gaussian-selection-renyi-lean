import Run18FloorHalf

/-! The limiting lower comparison in Theorem 29. A count refers to
positive tail entries after deletion of the leading atom. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {d j k r s : ℕ} {x m : ℝ}

def rung18P (m : ℝ) (r : ℕ) := (log (m/r)-1)^2
def rung18Cut (r s : ℕ) := exp 1*√((r:ℝ)*s)
def rung18Next (r : ℕ) := rung18Cut r (r+1)
def Rung18Win (d : ℕ) (m : ℝ) (r : ℕ) : Prop :=
  r ∈ Icc 1 d ∧ ∀ j ∈ Icc 1 d, rung18P m r ≤ rung18P m j

theorem rung18_positive (hr : 0 < r) (hs : 0 < s) : 0 < rung18Cut r s := by
  unfold rung18Cut
  positivity

theorem rung18_log (hr : 0 < r) (hs : 0 < s) :
    log (rung18Cut r s) = 1+(log r+log s)/2 := by
  have hp : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  have hq : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  rw [rung18Cut,log_mul (exp_pos _).ne' (by positivity),log_exp,log_sqrt (by positivity),
    log_mul hp.ne' hq.ne']

theorem rung18_factor (hm : 0 < m) (hr : 0 < r) (hs : 0 < s) :
    rung18P m r-rung18P m s = (log s-log r)*(2*(log m-log (rung18Cut r s))) := by
  rw [rung18P,rung18P,rung18_log hr hs,
    log_div hm.ne' (Nat.cast_pos.mpr hr).ne',log_div hm.ne' (Nat.cast_pos.mpr hs).ne']
  ring

end Selection
