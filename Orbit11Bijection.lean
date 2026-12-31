import Orbit11Index
import Orbit11Identify

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {α h : ℝ} {upper side : Bool} {p : Fin n → ℝ}

namespace Orbit11Index
variable (I J : Orbit11Index n)

theorem realization (ha : 1 < α) (hI : I.allowed upper α h)
    (σ : Equiv.Perm (Fin n)) (eq : p = I.law α h ∘ σ) :
    (I.m = 0 ∧ I.l = 0 ∧ I.u = 1/2 ∧ I.k = (positiveSupport p).card ∧
      h = log (positiveSupport p).card) ∨
    (h < log (positiveSupport p).card ∧ ∃ x y z, Orbit11Levels p I.k I.l I.m x y z ∧
      I.u = orbit11Fraction I.l α x y z) := by
  subst p
  by_cases hm : I.m = 0
  · rw [allowed,if_pos hm] at hI
    rw [law,if_pos hm]
    have hn := I.bound
    obtain ⟨_,hu⟩ := (orbit11_uniform_iff (p := orbit11Uniform n I.k) ha hI.1).mpr
      ⟨by omega,hI.2.2.2,rfl⟩
    rw [(hu.perm σ).support_card,Nat.add_zero]
    exact Or.inl ⟨hm,hI.2.1,hI.2.2.1,rfl,hI.2.2.2⟩
  rw [allowed,if_neg hm] at hI
  rw [law,if_neg hm]
  obtain ⟨x,y,z,L,e⟩ := hI.2.identify ha I.bound
  refine Or.inr ⟨?_,x,y,z,L.perm σ,e⟩
  rw [(L.perm σ).size,Nat.cast_add,Nat.cast_add]
  exact hI.2.hi

theorem equal (hk : I.k = J.k) (hl : I.l = J.l) (hm : I.m = J.m)
    (hu : I.u = J.u) : I = J := by
  cases I
  cases J
  simp_all

theorem unique (ha : 1 < α) (hI : I.allowed upper α h) (hJ : J.allowed side α h)
    (σ τ : Equiv.Perm (Fin n)) (eI : p = I.law α h ∘ σ) (eJ : p = J.law α h ∘ τ) :
    I = J := by
  rcases I.realization ha hI σ eI with hi|⟨hi,x,y,z,L,ei⟩ <;>
    rcases J.realization ha hJ τ eJ with hj|⟨hj,a,b,c,M,ej⟩
  · obtain ⟨him,hil,hiu,hik,_⟩ := hi
    obtain ⟨hjm,hjl,hju,hjk,_⟩ := hj
    exact I.equal J (hik.trans hjk.symm) (hil.trans hjl.symm) (him.trans hjm.symm)
      (hiu.trans hju.symm)
  · exact (hj.ne hi.2.2.2.2).elim
  · exact (hi.ne hj.2.2.2.2).elim
  obtain ⟨hk,hl,hm,he⟩ := L.identify M α
  exact I.equal J hk hl hm (ei.trans (he.trans ej.symm))

theorem list_unique (ha : 1 < α) (hp : p ∈ orbit11List upper n α h) :
    ∃! K : Orbit11Index n, K.allowed upper α h ∧ p = K.law α h := by
  obtain ⟨K,hK,eK⟩ := (list_iff ha).mp hp
  exact ⟨K,⟨hK,eK⟩,fun M hM => M.unique K ha hM.1 hK (Equiv.refl _) (Equiv.refl _) hM.2 eK⟩

end Orbit11Index

end Selection
