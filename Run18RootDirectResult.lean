import Run18RootDirectCount
import Run18RootRankResult
import Run18RootListResult

/-! For each admissible integer row the nonrecursive integral formula yields exactly the same angles as extraction at the first complete depth. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

def rootdirect18Row (k l m : ℕ) (α h : ℝ) : Finset ℝ :=
  if l = 0 then {1/2} else rootrank18List (rootdirect18F k l m α h)

theorem rootdirect18_triple (ha : 1 < α) (hr : Orbit11Row upper k l m)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) :
    u ∈ rootdirect18Row k l m α h ↔ Orbit11Root k l m α h u := by
  rw [rootdirect18Row,if_neg hl.ne',
    rootrank18_result (rootdirect18_cont ha hk hm lo hi)
      (rootdirect18_finite ha hr hk hl hm lo hi),Set.Finite.mem_toFinset,
    rootdirect18_set ha hk hl hm lo hi]
  rfl

theorem rootdirect18_result (ha : 1 < α) (hs : Orbit11Strip upper n k l m h) :
    rootdirect18Row k l m α h = rootlist18Row k l m α h := by
  rcases Nat.eq_zero_or_pos l with rfl|hl
  · simp [rootdirect18Row,rootlist18Row]
  rcases hs.2.2 with h₀|⟨hm,lo,hi,hr⟩
  · exact (hl.ne' h₀.2.1).elim
  ext u
  exact (rootdirect18_triple ha hr hs.2.1 hl hm lo hi).trans
    (rootlist18_row ha hr hs.2.1 hm lo hi).symm

end Selection
