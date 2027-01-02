import Run18SignRowsSigned

/-! The integer cube suffices to index the rows. Intersecting the global table with a tag recovers precisely its row, including empty rows. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

def newtonrows18Keys (n : ℕ) :=
  Finset.range (n+1) ×ˢ Finset.range (n+1) ×ˢ Finset.range (n+1)

def newtonrows18Tag (I : Orbit11Index n) := (I.k,I.l,I.m)

theorem newtonrows18_key (I : Orbit11Index n) :
    newtonrows18Tag I ∈ newtonrows18Keys n := by
  have hb := I.bound
  simp only [newtonrows18Tag,newtonrows18Keys,Finset.mem_product,Finset.mem_range]
  omega

theorem newtonrows18_tag (I : Orbit11Index n) (hi : I ∈ rootfull18Row upper n k l m α h) :
    newtonrows18Tag I = (k,l,m) := by
  classical
  unfold rootfull18Row at hi
  split at hi
  · obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hi
    rfl
  simp at hi

theorem newtonrows18_fiber (upper : Bool) (n k l m : ℕ) (α h : ℝ) :
    (rootfull18Index upper n α h).filter (fun I => newtonrows18Tag I = (k,l,m)) =
      rootfull18Row upper n k l m α h := by
  classical
  ext I
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hi,he⟩
    simp only [rootfull18Index,Finset.mem_biUnion] at hi
    obtain ⟨r,_,s,_,t,_,ht⟩ := hi
    have eq := (newtonrows18_tag I ht).symm.trans he
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,rfl,rfl⟩ := eq
    exact ht
  exact fun hi => ⟨signrows18_sub upper n k l m α h hi,newtonrows18_tag I hi⟩

end Selection
