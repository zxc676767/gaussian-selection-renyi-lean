import Orbit11Extract
import Orbit11Quadrature

/-! Integral tests for every open subarc and every optimal support size. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h a b u : ℝ} {upper : Bool} {p : Fin n → ℝ}

def orbit11Error (upper : Bool) (n k l m : ℕ) (α h u : ℝ) :=
  orbit11Track k l m α h u - orbit11Answer upper n α h

def orbit11Depth (upper : Bool) (n k l m : ℕ) (α h a b : ℝ) :=
  orbit11Trim (orbit11Error upper n k l m α h) a b

open Classical in
def orbit11Angle (upper : Bool) (n k l m : ℕ) (α h a b : ℝ) :=
  let d := orbit11Depth upper n k l m α h a b
  if orbit11Error upper n k l m α h (a+d) = 0 then a+d else b-d

namespace Orbit11Strip
variable (S : Orbit11Strip upper n k l m h)
include S

theorem err_cont (ha : 1 < α) :
    ContinuousOn (orbit11Error upper n k l m α h) (Ioo 0 1) :=
  (S.continuous ha).sub continuousOn_const

theorem has_winner (ha : 1 < α) (h₀ : 0 ≤ a) (h₁ : b ≤ 1) :
    0 < orbit11Depth upper n k l m α h a b ↔
      ∃ u ∈ Ioo a b, orbit11Track k l m α h u = orbit11Answer upper n α h := by
  rw [orbit11Depth,orbit11_hit (S.err_cont ha) h₀ h₁]
  simp only [orbit11Error,sub_eq_zero]

theorem extract (ha : 1 < α) (h₀ : 0 ≤ a) (h₁ : b ≤ 1)
    (ht : 0 < orbit11Depth upper n k l m α h a b) :
    let u := orbit11Angle upper n k l m α h a b
    u ∈ Ioo a b ∧ orbit11Track k l m α h u = orbit11Answer upper n α h := by
  obtain ⟨hl,hr,he⟩ := orbit11_extract (S.err_cont ha) h₀ h₁ ht
  dsimp only [orbit11Angle,orbit11Depth]
  split
  next h => exact ⟨hl,sub_eq_zero.mp h⟩
  next h => exact ⟨hr,sub_eq_zero.mp (he.resolve_left h)⟩

theorem size (ha : 1 < α) (hu : u ∈ Ioo (0:ℝ) 1) :
    (positiveSupport (orbit11Point α h u S.1)).card = k+l+m := by
  rcases S.2.2 with ⟨hm,hl,he⟩|⟨hm,_,_⟩
  · rw [orbit11Point,if_pos hm]
    have hn := S.1
    obtain ⟨_,ht⟩ := (orbit11_uniform_iff (p := orbit11Uniform n k) ha S.2.1).mpr
      ⟨by omega,he,rfl⟩
    rw [ht.support_card,hl,hm,Nat.add_zero]
  have H : Orbit11Shape k l m u := ⟨S.2.1,hm,hu.1,hu.2⟩
  rw [orbit11Point,if_neg hm.ne',(Orbit11Block.canon S.1).ray_support H,Orbit11Block.size]

end Orbit11Strip

def Orbit11Opt [NeZero n] (upper : Bool) (α h : ℝ) (p : Fin n → ℝ) :=
  Law p ∧ entropy α p = h ∧ if upper then
    IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p
  else IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p

theorem orbit11_support_perm (p : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    (positiveSupport (p ∘ σ)).card = (positiveSupport p).card := by
  have he : positiveSupport (p ∘ σ) = (positiveSupport p).image σ.symm := by
    ext i
    simp only [mem_positiveSupport,Function.comp_apply,Finset.mem_image]
    constructor
    · intro hi
      exact ⟨σ i,hi,σ.symm_apply_apply i⟩
    rintro ⟨j,hj,rfl⟩
    simpa using hj
  rw [he,Finset.card_image_of_injective _ σ.symm.injective]

variable [NeZero n]

theorem orbit11_opt_iff (ha : 1 < α) :
    Orbit11Opt upper α h p ↔
      ∃ k l m, ∃ S : Orbit11Strip upper n k l m h, ∃ u ∈ Ioo (0:ℝ) 1,
        orbit11Track k l m α h u = orbit11Answer upper n α h ∧
        ∃ σ : Equiv.Perm (Fin n), p = orbit11Point α h u S.1 ∘ σ := by
  cases upper
  · exact orbit11_min_direct ha
  exact orbit11_max_direct ha

theorem Orbit11Strip.winner (S : Orbit11Strip upper n k l m h)
    (ha : 1 < α) (h₀ : 0 ≤ a) (h₁ : b ≤ 1)
    (ht : 0 < orbit11Depth upper n k l m α h a b) :
    let u := orbit11Angle upper n k l m α h a b
    u ∈ Ioo a b ∧ Orbit11Opt upper α h (orbit11Point α h u S.1) ∧
    (positiveSupport (orbit11Point α h u S.1)).card = k+l+m := by
  obtain ⟨hu,he⟩ := S.extract ha h₀ h₁ ht
  have hu' := orbit11_interior h₀ h₁ hu
  exact ⟨hu,(orbit11_opt_iff ha).mpr ⟨_,_,_,S,_,hu',he,Equiv.refl _,rfl⟩,S.size ha hu'⟩

def Orbit11Supports (upper : Bool) (n : ℕ) (α h : ℝ) : Set ℕ :=
  {r | ∃ k l m, Orbit11Strip upper n k l m h ∧ k+l+m = r ∧
    0 < orbit11Depth upper n k l m α h 0 1}

theorem orbit11_supports_iff (ha : 1 < α) {r : ℕ} :
    r ∈ Orbit11Supports upper n α h ↔
      ∃ p : Fin n → ℝ, Orbit11Opt upper α h p ∧ (positiveSupport p).card = r := by
  constructor
  · rintro ⟨k,l,m,S,rfl,ht⟩
    obtain ⟨_,hp,hc⟩ := S.winner ha le_rfl le_rfl ht
    exact ⟨_,hp,hc⟩
  rintro ⟨q,hq,rfl⟩
  obtain ⟨k,l,m,S,v,hv,he,σ,rfl⟩ := (orbit11_opt_iff ha).mp hq
  rw [orbit11_support_perm,S.size ha hv]
  exact ⟨_,_,_,S,rfl,(S.has_winner ha le_rfl le_rfl).mpr ⟨v,hv,he⟩⟩

end Selection
