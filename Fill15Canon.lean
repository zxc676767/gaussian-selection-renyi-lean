import Fill15Orbits

noncomputable section
open Set Real
namespace Selection

variable {n : ℕ} {α h : ℝ} {p : Fin n → ℝ}

def fill15Model (i : ↥(fill15Keys n α h)) : Fin n → ℝ :=
  orbit11Point α h (1/2) (fill15_key.mp i.property).2.1.1

theorem fill15_model (i : ↥(fill15Keys n α h)) :
    Fill15Orbit α h (fill15Model i) i.val := by
  have hi := fill15_key.mp i.property
  exact ⟨_,_,hi.2.1,hi.1,Equiv.refl _,rfl⟩

theorem fill15_perm (i : ↥(fill15Keys n α h)) (σ : Equiv.Perm (Fin n)) :
    Fill15Orbit α h (fill15Model i ∘ σ) i.val := by
  have hi := fill15_key.mp i.property
  exact ⟨_,_,hi.2.1,hi.1,σ,rfl⟩

theorem fill15_same (ha : 1 < α) (i j : ↥(fill15Keys n α h)) :
    (∃ σ : Equiv.Perm (Fin n), fill15Model i = fill15Model j ∘ σ) ↔ i = j := by
  constructor
  · rintro ⟨σ,e⟩
    have h1 := fill15_model i
    rw [e] at h1
    exact Subtype.ext (h1.unique (fill15_perm j σ) ha)
  rintro rfl
  exact ⟨Equiv.refl _,rfl⟩

variable [NeZero n]

theorem fill15_unique (han : Node12Analytic) (hc : Node12Rounding) (ha : 1 < α) :
    Orbit11Opt false α h p ↔ ∃! i : ↥(fill15Keys n α h),
      ∃ σ : Equiv.Perm (Fin n), p = fill15Model i ∘ σ := by
  rw [fill15_distribution han hc ha]
  constructor
  · rintro ⟨k,m,S,w,hv,H⟩
    have hi := fill15_key.mpr ((fill15_hit S).mpr (show Fill15Row n α h k m from ⟨S,w,hv⟩))
    let i : ↥(fill15Keys n α h) := ⟨_,hi⟩
    have hp : Fill15Orbit α h p i.val := ⟨k,m,S,rfl,H⟩
    refine ⟨i,hp.perm (fill15_model i),?_⟩
    rintro j ⟨σ,he⟩
    rw [he] at hp
    exact Subtype.ext ((fill15_perm j σ).unique hp ha)
  rintro ⟨i,H,_⟩
  have hi := fill15_key.mp i.property
  exact ⟨_,_,hi.2.1,hi.2.2.1,hi.2.2.2,H⟩

end Selection