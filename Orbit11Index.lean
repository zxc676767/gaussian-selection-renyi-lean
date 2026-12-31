import Orbit11Flat
import Orbit11Value

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {α h : ℝ} {p : Fin n → ℝ} {upper : Bool}

/-- Integer multiplicities and one real variable. A zero final
multiplicity denotes a uniform law, and a zero middle multiplicity
with a positive final multiplicity denotes a two-level law. -/
structure Orbit11Index (n : ℕ) where
  k : ℕ
  l : ℕ
  m : ℕ
  u : ℝ
  bound : k+l+m ≤ n

namespace Orbit11Index
variable (I : Orbit11Index n)

def allowed (upper : Bool) (α h : ℝ) (I : Orbit11Index n) : Prop :=
  if I.m = 0 then 0 < I.k ∧ I.l = 0 ∧ I.u = 1/2 ∧ h = log I.k
  else Orbit11Row upper I.k I.l I.m ∧ Orbit11Root I.k I.l I.m α h I.u

def law (α h : ℝ) (I : Orbit11Index n) :=
  if I.m = 0 then orbit11Uniform n I.k else orbit11Law α h I.u I.bound

def cost (α h : ℝ) (I : Orbit11Index n) :=
  if I.m = 0 then orbit11UniformWidth I.k else orbit11Width I.k I.l I.m α h I.u

theorem vector_mem (ha : 1 < α) (hI : I.allowed upper α h) :
    I.law α h ∈ orbit11List upper n α h := by
  by_cases hm : I.m = 0
  · rw [allowed,if_pos hm] at hI
    rw [law,if_pos hm]
    have hn := I.bound
    obtain ⟨ht,hu⟩ := (orbit11_uniform_iff (p := orbit11Uniform n I.k) ha hI.1).mpr
      ⟨by omega,hI.2.2.2,rfl⟩
    exact Or.inl ⟨ht,_,hI.1,hu⟩
  rw [allowed,if_neg hm] at hI
  exact Or.inr ⟨_,_,_,I.bound,hI.1,I.u,hI.2,if_neg hm⟩

theorem value [NeZero n] (ha : 1 < α) (hI : I.allowed upper α h) :
    gaussianWidth (I.law α h) = I.cost α h := by
  by_cases hm : I.m = 0
  · rw [allowed,if_pos hm] at hI
    rw [law,cost,if_pos hm,if_pos hm]
    have hn := I.bound
    obtain ⟨ht,hu⟩ := (orbit11_uniform_iff (p := orbit11Uniform n I.k) ha hI.1).mpr
      ⟨by omega,hI.2.2.2,rfl⟩
    exact orbit11_uniform_width ha ht hI.1 hu
  rw [allowed,if_neg hm] at hI
  rw [law,cost,if_neg hm,if_neg hm]
  exact hI.2.value ha I.bound

theorem feasible [NeZero n] (ha : 1 < α) (hI : I.allowed upper α h) :
    Law (I.law α h) ∧ entropy α (I.law α h) = h ∧ Antitone (I.law α h) ∧
      Full10Stationary α h (I.law α h) := by
  have ht := I.vector_mem ha hI
  obtain ⟨hl,he⟩ := orbit11_list_feasible ha ht
  exact ⟨hl,he,orbit11_list_sorted ha ht,orbit11_list_stationary ha ht⟩

theorem list_iff (ha : 1 < α) :
    p ∈ orbit11List upper n α h ↔
      ∃ I : Orbit11Index n, I.allowed upper α h ∧ p = I.law α h := by
  constructor
  · rintro (⟨ht,k,hk,hu⟩|⟨k,l,m,hn,hw,u,R,rfl⟩)
    · obtain ⟨hn,he,hp⟩ := (orbit11_uniform_iff ha hk).mp ⟨ht,hu⟩
      exact ⟨⟨k,0,0,1/2,hn⟩,by simp [allowed,hk,he],by simpa [law] using hp⟩
    exact ⟨⟨k,l,m,u,hn⟩,by simp [allowed,R.shape.right.ne',hw,R],
      by simp [law,R.shape.right.ne']⟩
  rintro ⟨J,hJ,rfl⟩
  exact J.vector_mem ha hJ

end Orbit11Index

end Selection
