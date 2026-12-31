import Orbit11Count
import Orbit11Pattern
import Orbit11Audit

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} [NeZero n] {α h u v : ℝ} {upper : Bool} {p : Fin n → ℝ}

/-- No pair of entries represents the same permutation orbit. -/
def Orbit11Separated (W : Finset (Fin n → ℝ)) : Prop :=
  ∀ p ∈ W, ∀ q ∈ W, ∀ σ : Equiv.Perm (Fin n), p = q ∘ σ → p = q

namespace Orbit11Strip
variable (S : Orbit11Strip upper n k l m h)
include S

theorem winning_index (ha : 1 < α) (hl : 0 < l) (hu : u ∈ Ioo (0:ℝ) 1)
    (he : orbit11Error upper n k l m α h u = 0) :
    let I : Orbit11Index n := ⟨k,l,m,u,S.1⟩
    I.allowed upper α h ∧ orbit11Point α h u S.1 = I.law α h := by
  have R := S.winner_root ha hl hu (sub_eq_zero.mp he)
  have hr : Orbit11Row upper k l m := by
    rcases S.2.2 with ⟨_,e,_⟩|⟨_,_,_,r⟩
    · exact (hl.ne' e).elim
    exact r
  intro I
  have hi : I.allowed upper α h := by
    simp [I,Orbit11Index.allowed,R.shape.right.ne',hr,R]
  exact ⟨hi,(I.track ha hi).1⟩

theorem distinct (ha : 1 < α) (hl : 0 < l)
    (hu : u ∈ Ioo (0:ℝ) 1 ∧ orbit11Error upper n k l m α h u = 0)
    (hv : v ∈ Ioo (0:ℝ) 1 ∧ orbit11Error upper n k l m α h v = 0)
    (σ : Equiv.Perm (Fin n))
    (eq : orbit11Point α h u S.1 = orbit11Point α h v S.1 ∘ σ) : u = v := by
  obtain ⟨hI,eI⟩ := S.winning_index ha hl hu.1 hu.2
  obtain ⟨hJ,eJ⟩ := S.winning_index ha hl hv.1 hv.2
  rw [eJ] at eq
  exact congrArg Orbit11Index.u
    (Orbit11Index.unique _ _ ha hI hJ (Equiv.refl _) σ eI eq)

theorem realize (ha : 1 < α) (hp : Orbit11Opt upper α h p)
    (hk : Orbit11Pattern p k l m) :
    ∃ u, (u ∈ Ioo (0:ℝ) 1 ∧ orbit11Error upper n k l m α h u = 0) ∧
      ∃ σ : Equiv.Perm (Fin n), p = orbit11Point α h u S.1 ∘ σ := by
  obtain ⟨r,s,t,T,u,hu,he,σ,rfl⟩ := (orbit11_opt_iff ha).mp hp
  obtain ⟨h₁,h₂,h₃⟩ := hk.unique ((T.pattern ha hu).perm σ)
  subst r s t
  exact ⟨u,⟨hu,sub_eq_zero.mpr he⟩,σ,rfl⟩

theorem many (ha : 1 < α) (hl : 0 < l) (d : ℕ) :
    d ≤ (orbit11Hits (orbit11Error upper n k l m α h) d 0 1).card ↔
      ∃ W : Finset (Fin n → ℝ), d ≤ W.card ∧ Orbit11Separated W ∧
        ∀ p ∈ W, Orbit11Opt upper α h p ∧ Orbit11Pattern p k l m := by
  classical
  rw [orbit11_hits_iff (S.err_cont ha) le_rfl le_rfl]
  let P := fun u => orbit11Point α h u S.1
  constructor
  · rintro ⟨U,hU,h⟩
    have hi : Set.InjOn P U := fun _ hx _ hy e => S.distinct ha hl (h _ hx) (h _ hy)
      (Equiv.refl _) e
    refine ⟨U.image P,by rwa [Finset.card_image_iff.mpr hi],?_,?_⟩
    · intro p hp q hq σ eq
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hq
      exact congrArg P (S.distinct ha hl (h _ hx) (h _ hy) σ eq)
    intro p hp
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hu,he⟩ := h x hx
    exact ⟨(orbit11_opt_iff ha).mpr ⟨_,_,_,S,x,hu,sub_eq_zero.mp he,Equiv.refl _,rfl⟩,
      S.pattern ha hu⟩
  rintro ⟨W,hW,hsep,hpat⟩
  have hex (p : Fin n → ℝ) :
      ∃ u, p ∈ W → (u ∈ Ioo (0:ℝ) 1 ∧ orbit11Error upper n k l m α h u = 0) ∧
        ∃ σ : Equiv.Perm (Fin n), p = P u ∘ σ := by
    by_cases hp : p ∈ W
    · obtain ⟨u,hu⟩ := S.realize ha (hpat p hp).1 (hpat p hp).2
      exact ⟨u,fun _ => hu⟩
    exact ⟨0,fun e => (hp e).elim⟩
  choose f hf using hex
  have hi : Set.InjOn f W := by
    intro p hp q hq he
    obtain ⟨σ,hσ⟩ := (hf p hp).2
    obtain ⟨τ,hτ⟩ := (hf q hq).2
    apply hsep p hp q hq (σ.trans τ.symm)
    rw [hσ,hτ]
    ext i
    simp [he]
  refine ⟨W.image f,by rwa [Finset.card_image_iff.mpr hi],?_⟩
  intro x hx
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
  exact (hf p hp).1

end Orbit11Strip

end Selection
