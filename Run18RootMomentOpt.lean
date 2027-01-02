import Run18RootMomentRow
import Orbit11Winners

/-! On each listed angle, equality to the integral optimum value is equivalent to global optimality of the corresponding law. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

theorem rootmoment18_opt [NeZero n] (ha : 1 < α) (hs : Orbit11Strip upper n k l m h)
    (hu : u ∈ rootdirect18Row k l m α h) :
    orbit11Track k l m α h u = orbit11Answer upper n α h ↔
      Orbit11Opt upper α h (orbit11Point α h u hs.1) := by
  let I : Orbit11Index n := ⟨k,l,m,u,hs.1⟩
  rw [rootdirect18_result ha hs] at hu
  have hI : I.allowed upper α h := (rootlist18_result ha I).mpr ⟨hs,hu⟩
  have hu' : u ∈ Ioo (0:ℝ) 1 := (I.strip hI).2
  obtain ⟨hp,he,hw⟩ := hs.feasible ha hu'
  rw [← hw,Orbit11Opt]
  cases upper
  · simp only [Bool.false_eq_true,if_false,hp,he,true_and,orbit11_min_test ha hp he]
  simp only [if_true,hp,he,true_and,orbit11_max_test ha hp he]

end Selection
