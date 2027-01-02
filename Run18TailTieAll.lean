import Run18TailBranchPair
import Run18TailRegionCount

/-! When a multiplicity wins every placement of the corresponding two masses wins. -/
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

def tailtie18Orbit (n l : ℕ) (a h : ℝ) :=
  {p : Fin (n+1) → ℝ | Law p ∧ entropy a p = h ∧ TwoPattern p 1 l}

theorem tailtie18_fill (hl : 0 < l) (ha : 1 < a) (hw : tailbr18Win n l a h)
    (hp : p ∈ tailtie18Orbit n l a h) : Orbit11Opt false a h p := by
  obtain ⟨q,hq,ht⟩ := hw
  obtain ⟨σ,rfl⟩ := tailflat18_orbit ha hl hp.1 hp.2.1 hp.2.2 hq.1 hq.2.1 ht
  exact full18_permute hq σ

theorem tailtie18_union (hd : 0 < d) (hl : 0 < l) (ha : 1 < a)
    (ht : tailbr18Tie n d l a h) :
    {p : Fin (n+1) → ℝ | Orbit11Opt false a h p} =
      tailtie18Orbit n d a h ∪ tailtie18Orbit n l a h := by
  ext p
  constructor
  · intro hp
    change Orbit11Opt false a h p at hp
    rcases ht.1 p hp with hv|hv
    · exact Or.inl ⟨hp.1,hp.2.1,hv⟩
    exact Or.inr ⟨hp.1,hp.2.1,hv⟩
  rintro (hp|hp)
  · exact tailtie18_fill hd ha ht.2.1 hp
  exact tailtie18_fill hl ha ht.2.2 hp

theorem tailtie18_disjoint (n : ℕ) (hne : d ≠ l) (a h : ℝ) :
    Disjoint (tailtie18Orbit n d a h) (tailtie18Orbit n l a h) := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  exact hne (Nat.add_left_cancel (hp.2.2.support_card.symm.trans hq.2.2.support_card))

end Selection
