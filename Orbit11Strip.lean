import Orbit11Angle
import Orbit11Direct
import Orbit11Index

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u : ℝ} {upper : Bool}

/-- A finite set of integer rows. On a nonuniform row the entropy
condition is sufficient for the entire open angular interval. -/
def Orbit11Strip (upper : Bool) (n k l m : ℕ) (h : ℝ) : Prop :=
  k+l+m ≤ n ∧ 0 < k ∧
    ((m = 0 ∧ l = 0 ∧ h = log k) ∨
     (0 < m ∧ log k < h ∧ h < log ((k:ℝ)+l+m) ∧ Orbit11Row upper k l m))

def orbit11Point (α h u : ℝ) (hn : k+l+m ≤ n) :=
  if m = 0 then orbit11Uniform n k
  else (Orbit11Block.canon hn).ray u (orbit11Direct k l m α h u)

def orbit11Track (k l m : ℕ) (α h u : ℝ) :=
  if m = 0 then orbit11UniformWidth k
  else orbit11Value k l m u (orbit11Direct k l m α h u)

namespace Orbit11Strip
variable (S : Orbit11Strip upper n k l m h)
include S

theorem feasible [NeZero n] (ha : 1 < α) (hu : u ∈ Ioo (0:ℝ) 1) :
    let p := orbit11Point α h u S.1
    Law p ∧ entropy α p = h ∧ gaussianWidth p = orbit11Track k l m α h u := by
  dsimp only [orbit11Point,orbit11Track]
  rcases S.2.2 with ⟨hm,_,he⟩|⟨hm,lo,hi,_⟩
  · rw [if_pos hm,if_pos hm]
    have hn := S.1
    obtain ⟨ht,hu⟩ := (orbit11_uniform_iff (p := orbit11Uniform n k) ha S.2.1).mpr
      ⟨by omega,he,rfl⟩
    exact ⟨ht.1,ht.2.1,orbit11_uniform_width ha ht S.2.1 hu⟩
  have H : Orbit11Shape k l m u := ⟨S.2.1,hm,hu.1,hu.2⟩
  rw [if_neg hm.ne',if_neg hm.ne',orbit11_direct_eq H ha lo hi]
  exact orbit11_arc_feasible H ha lo hi S.1

theorem continuous (ha : 1 < α) :
    ContinuousOn (orbit11Track k l m α h) (Ioo 0 1) := by
  rcases S.2.2 with ⟨hm,_,_⟩|⟨hm,lo,hi,_⟩
  · simp only [orbit11Track,hm,if_true]
    exact continuousOn_const
  apply (orbit11_width_cont S.2.1 hm ha lo hi).congr
  intro v hv
  have H : Orbit11Shape k l m v := ⟨S.2.1,hm,hv.1,hv.2⟩
  rw [orbit11Track,if_neg hm.ne',orbit11_direct_eq H ha lo hi]
  rfl

end Orbit11Strip

namespace Orbit11Index
variable (I : Orbit11Index n)

theorem strip (hI : I.allowed upper α h) :
    Orbit11Strip upper n I.k I.l I.m h ∧ I.u ∈ Ioo (0:ℝ) 1 := by
  by_cases hm : I.m = 0
  · rw [allowed,if_pos hm] at hI
    refine ⟨⟨I.bound,hI.1,Or.inl ⟨hm,hI.2.1,hI.2.2.2⟩⟩,?_⟩
    rw [hI.2.2.1]
    norm_num
  rw [allowed,if_neg hm] at hI
  exact ⟨⟨I.bound,hI.2.shape.left,Or.inr ⟨hI.2.shape.right,hI.2.lo,hI.2.hi,hI.1⟩⟩,
    hI.2.shape.middle,hI.2.shape.bound⟩

theorem track (ha : 1 < α) (hI : I.allowed upper α h) :
    orbit11Point α h I.u I.bound = I.law α h ∧
    orbit11Track I.k I.l I.m α h I.u = I.cost α h := by
  by_cases hm : I.m = 0
  · simp only [orbit11Point,orbit11Track,law,cost,hm,if_true,and_self]
  rw [allowed,if_neg hm] at hI
  simp only [orbit11Point,orbit11Track,law,cost,if_neg hm,orbit11Law,orbit11Width,
    orbit11_direct_scale hI.2.shape ha (hI.2.scale ha),and_self]

end Orbit11Index

end Selection
