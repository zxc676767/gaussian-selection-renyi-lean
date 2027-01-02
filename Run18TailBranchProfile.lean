import Orbit11Param
import Orbit11Identify
import Orbit11Ranks

/-! Canonical entropy profiles for one leader and a prescribed number of equal positive followers. -/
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

def tailbr18W (l : ℕ) (a h : ℝ) := orbit11Track 1 0 l a h (1/2)

def tailbr18Law (hl : l ≤ n) (a h : ℝ) :=
  orbit11Law a h (1/2) (show 1+0+l ≤ n+1 by omega)

theorem tailbr18_param (hl : 0 < l) (ha : 1 < a) :
    Orbit11Param (Ioo (0:ℝ) (log 2)) 1 0 l (fun _ => a) (fun h => h) (fun _ => 1/2) := by
  refine ⟨Nat.one_pos,hl,continuousOn_const,continuousOn_id,continuousOn_const,
    fun _ _ => ha,fun h hh => ?_,fun h hh => ?_,fun _ _ => by norm_num⟩
  · simpa only [Nat.cast_one,log_one] using hh.1
  have hp : 1 ≤ (l:ℝ) := by exact_mod_cast hl
  exact hh.2.trans_le (log_le_log (by norm_num) (by push_cast; linarith only [hp]))

theorem tailbr18_cont (hl : 0 < l) (ha : 1 < a) :
    ContinuousOn (tailbr18W l a) (Ioo (0:ℝ) (log 2)) :=
  (tailbr18_param hl ha).track

end Selection
