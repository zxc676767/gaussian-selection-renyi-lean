import Run18RootDirectResult
import Run18RootTraceResult

/-! On each admissible row the trace sums any scalar function of the candidate width once per distinct angle. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

def rootmoment18 (k l m : ℕ) (α h : ℝ) (g : ℝ → ℝ) : ℝ :=
  if l = 0 then g (orbit11Track k l m α h (1/2))
  else roottrace18 (rootdirect18F k l m α h) (fun u => g (orbit11Track k l m α h u))

theorem rootmoment18_row (ha : 1 < α) (hs : Orbit11Strip upper n k l m h) (g : ℝ → ℝ) :
    rootmoment18 k l m α h g =
      ∑ u ∈ rootdirect18Row k l m α h, g (orbit11Track k l m α h u) := by
  rcases Nat.eq_zero_or_pos l with rfl|hl
  · simp [rootmoment18,rootdirect18Row]
  rcases hs.2.2 with h₀|⟨hm,lo,hi,hr⟩
  · exact (hl.ne' h₀.2.1).elim
  rw [rootmoment18,if_neg hl.ne',rootdirect18Row,if_neg hl.ne']
  exact (roottrace18_result (rootdirect18_cont ha hs.2.1 hm lo hi)
    (rootdirect18_finite ha hr hs.2.1 hl hm lo hi) (fun u => g (orbit11Track k l m α h u))).2

end Selection
