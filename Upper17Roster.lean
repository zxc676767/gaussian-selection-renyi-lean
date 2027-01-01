import Upper17Tight
import Mathlib.Data.Fintype.Perm

noncomputable section
open Set Real
namespace Selection

open Classical in
/-- Expand permutations and remove duplicates before comparing layers. -/
def upper17Roster (n : ℕ) (α h : ℝ) (d : ℕ) : Finset (Fin n → ℝ) :=
  ((upper17Net n α h d) ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin n)))).image
    (fun t => t.1 ∘ t.2)

theorem upper17_card (n : ℕ) (α h : ℝ) (d : ℕ) :
    (upper17Roster n α h d).card ≤ (⌈exp h⌉₊-1)*2*d*n.factorial := by
  classical
  unfold upper17Roster
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product,Finset.card_univ,Fintype.card_perm,Fintype.card_fin]
  exact Nat.mul_le_mul_right n.factorial (upper17_net_size n α h d)

variable {n d : ℕ} {α h : ℝ} {p : Fin n → ℝ}

theorem upper17_roster_mem :
    p ∈ upper17Roster n α h d ↔ p ∈ upper17All n α h d := by
  classical
  unfold upper17Roster
  constructor
  · intro hp
    obtain ⟨⟨q,σ⟩,hmem,he⟩ := Finset.mem_image.mp hp
    exact ⟨q,(Finset.mem_product.mp hmem).1,σ,he.symm⟩
  rintro ⟨q,hq,σ,rfl⟩
  exact Finset.mem_image.mpr ⟨(q,σ),Finset.mem_product.mpr ⟨hq,Finset.mem_univ _⟩,rfl⟩

variable [NeZero n]

theorem upper17_roster (ha : 1 < α) (hh : h ∈ Ioo 0 (log n))
    (hd : upper17BinLimit n α h ≤ d) :
    p ∈ upper17Roster n α h d ↔ Orbit11Opt true α h p := by
  rw [upper17_roster_mem,upper17_disjoint ha hh hd]
  rfl

/-- Even before the sufficient bound, no spurious point can appear.
Thus comparing cardinalities suffices, even for non-nested meshes. -/
theorem upper17_subset (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) (d : ℕ) :
    upper17Roster n α h d ⊆ upper17Roster n α h (upper17BinLimit n α h) := by
  intro p hp
  exact (upper17_roster ha hh le_rfl).mpr (upper17_sound ha hh (upper17_roster_mem.mp hp))

def Upper17Complete (n : ℕ) [NeZero n] (α h : ℝ) (d : ℕ) : Prop :=
  ∀ p : Fin n → ℝ, p ∈ upper17Roster n α h d ↔ Orbit11Opt true α h p

def upper17Size (n : ℕ) (α h : ℝ) (d : ℕ) := (upper17Roster n α h d).card

theorem upper17_size_iff (ha : 1 < α) (hh : h ∈ Ioo 0 (log n)) :
    upper17Size n α h d = upper17Size n α h (upper17BinLimit n α h) ↔
      Upper17Complete n α h d := by
  have htop : Upper17Complete n α h (upper17BinLimit n α h) :=
    fun _ => upper17_roster ha hh le_rfl
  constructor
  · intro hs p
    rw [Finset.eq_of_subset_of_card_le (upper17_subset ha hh d) (le_of_eq hs.symm)]
    exact htop p
  intro hc
  exact congrArg Finset.card (Finset.ext fun p => (hc p).trans (htop p).symm)

end Selection
