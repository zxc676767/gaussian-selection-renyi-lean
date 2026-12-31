import Orbit11Global
import Orbit11Index
import Orbit11Identify
import Orbit11Ranks

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {α h : ℝ}

namespace Orbit11Index
variable (I : Orbit11Index n)

def size : ℕ := I.k+I.l+I.m

/-- The rank and entropy filters involve only scalar inputs and
multiplicities. The first disjunction on each side preserves the
ordinary endpoint family in all dimensions. -/
def maxTable (α h : ℝ) (I : Orbit11Index n) : Prop :=
  I.allowed true α h ∧ (0 < h → I.size = n ∧
    (I.m = 0 ∨ (I.k = 1 ∧ I.l = 0) ∨ n ≤ rankN (rankU (α-1))))

def minTable (α h : ℝ) (I : Orbit11Index n) : Prop :=
  I.allowed false α h ∧ ⌈exp h⌉₊ ≤ I.size ∧
    (I.m = 0 ∨ (I.l = 0 ∧ I.m = 1) ∨ I.size ≤ 1 + rankN (rankR (α-1))) ∧
    (0 < I.l → I.size ≤ curve10Limit (α-1) ∧ h < log (curve10Limit (α-1)) ∧
      (1.1 ≤ α → α ≤ 1.25 →
        I.size = 3 ∧ binary10Edge α binary10C < h ∧ h < log 3))

theorem support {upper : Bool} (ha : 1 < α) (hI : I.allowed upper α h) :
    (positiveSupport (I.law α h)).card = I.size := by
  by_cases hm : I.m = 0
  · rw [allowed,if_pos hm] at hI
    rw [law,if_pos hm]
    have hn := I.bound
    obtain ⟨_,hu⟩ := (orbit11_uniform_iff (p := orbit11Uniform n I.k) ha hI.1).mpr
      ⟨by omega,hI.2.2.2,rfl⟩
    rw [hu.support_card,size,hm,hI.2.1,Nat.add_zero]
  rw [allowed,if_neg hm] at hI
  rw [law,if_neg hm]
  exact hI.2.support_size I.bound

theorem levels {upper : Bool} (ha : 1 < α) (hI : I.allowed upper α h) (hm : I.m ≠ 0) :
    ∃ x y z, Orbit11Levels (I.law α h) I.k I.l I.m x y z := by
  rw [allowed,if_neg hm] at hI
  rw [law,if_neg hm]
  obtain ⟨x,y,z,L,_⟩ := hI.2.identify ha I.bound
  exact ⟨x,y,z,L⟩

theorem max_table (ha : 1 < α) (hI : I.allowed true α h)
    (hq : I.law α h ∈ orbit11Upper n α h) : I.maxTable α h := by
  refine ⟨hI,fun hh => ?_⟩
  obtain ⟨hpos,hr⟩ := hq.2 hh
  have he : positiveSupport (I.law α h) = Finset.univ := by
    ext i
    exact iff_of_true (mem_positiveSupport.mpr (hpos i)) (Finset.mem_univ i)
  refine ⟨by rw [← I.support ha hI,he,Finset.card_univ,Fintype.card_fin],?_⟩
  by_cases hm : I.m = 0
  · exact Or.inl hm
  obtain ⟨x,y,z,L⟩ := I.levels ha hI hm
  exact Or.inr (hr.imp_left L.rank_max)

theorem min_table (ha : 1 < α) (hI : I.allowed false α h)
    (hq : I.law α h ∈ orbit11Lower n α h) : I.minTable α h := by
  obtain ⟨_,hl,hr,h3⟩ := hq
  rw [I.support ha hI] at hl hr h3
  refine ⟨hI,hl,?_⟩
  by_cases hm : I.m = 0
  · rw [allowed,if_pos hm] at hI
    exact ⟨Or.inl hm,fun h => (h.ne' hI.2.1).elim⟩
  obtain ⟨x,y,z,L⟩ := I.levels ha hI hm
  refine ⟨Or.inr (hr.imp_left L.rank_min),fun h => h3 ?_⟩
  rw [L.three h]
  decide

end Orbit11Index

end Selection
