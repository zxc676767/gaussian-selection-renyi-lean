import Run18SameTieFinite

/-! Finitely many positive entropy values with two minimizing distributions inequivalent under relabeling. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {i j : ℕ} {p q : Fin n → ℝ} [NeZero n]

theorem sametie18_result (ha : 1 < α) :
    {h : ℝ | 0 < h ∧ ∃ p q : Fin n → ℝ, Orbit11Opt false α h p ∧
      Orbit11Opt false α h q ∧ ¬∃ σ : Equiv.Perm (Fin n), p = q ∘ σ}.Finite := by
  refine (sametie18_finite (n:=n) ha).subset ?_
  rintro h ⟨hh,p,q,hp,hq,hne⟩
  obtain ⟨i,⟨σ,rfl⟩,_⟩ := (gaussian15_unique ha).mp hp
  obtain ⟨j,⟨τ,rfl⟩,_⟩ := (gaussian15_unique ha).mp hq
  refine ⟨hh,i.val,i.property,j.val,j.property,?_⟩
  intro he
  obtain rfl : i = j := Subtype.ext he
  exact hne ((fill15_perm i σ).perm (fill15_perm i τ))

end Selection
