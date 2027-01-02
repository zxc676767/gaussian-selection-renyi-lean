import Run18RootFullIndex
import Run18RootSelectFilter

/-! The integral comparison on the direct finite table preserves both winning index sets exactly. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

def rootfull18Value (α h : ℝ) (I : Orbit11Index n) :=
  orbit11Track I.k I.l I.m α h I.u

open Classical in
def rootfull18Win (upper : Bool) (n : ℕ) (α h : ℝ) : Finset (Orbit11Index n) :=
  let C := rootfull18Index upper n α h
  let f := rootfull18Value (n := n) α h
  C.filter fun I => if upper then ∀ J ∈ C, f J ≤ f I
                    else ∀ J ∈ C, f I ≤ f J

theorem rootfull18_win (ha : 1 < α) :
    rootfull18Win upper n α h = rootselect18Index upper n α h := by
  classical
  have he (I : Orbit11Index n) (hI : I ∈ roottable18Index upper n α h) :
      rootfull18Value α h I = I.cost α h :=
    (I.track ha ((roottable18_index ha I).mp hI)).2
  ext I
  simp only [rootfull18Win,rootfull18_index ha,rootselect18Index,Finset.mem_filter]
  refine and_congr_right fun hI => ?_
  rw [he I hI]
  split
  · exact forall_congr' fun J => forall_congr' fun hJ => by rw [he J hJ]
  exact forall_congr' fun J => forall_congr' fun hJ => by rw [he J hJ]

end Selection
