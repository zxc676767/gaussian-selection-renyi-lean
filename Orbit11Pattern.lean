import Orbit11Winners
import Orbit11Identify
import TwoLevelGrid

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m r s t : ℕ} {p : Fin n → ℝ} {α h u x y z : ℝ} {upper : Bool}

/-- The exact multiplicity pattern of a possibly unlabelled optimizer. -/
def Orbit11Pattern (p : Fin n → ℝ) (k l m : ℕ) : Prop :=
  (0 < k ∧ l = 0 ∧ m = 0 ∧ TwoPattern p k 0) ∨
    ∃ x y z, Orbit11Levels p k l m x y z

theorem Orbit11Levels.not_uniform (L : Orbit11Levels p k l m x y z)
    (ht : TwoPattern p r 0) : False := by
  obtain ⟨a,b,U⟩ := ht
  have hu (i : Fin n) (hi : 0 < p i) : p i = a := by
    have hm := mem_positiveSupport.mpr hi
    rw [U.support,Finset.card_eq_zero.mp U.2.2.2.1,Finset.union_empty] at hm
    exact mem_massClass.mp hm
  obtain ⟨i,hi⟩ := L.exists_a
  obtain ⟨j,hj⟩ := L.exists_c
  have hx := hu i (((L.pos.trans L.low).trans L.top).trans_eq hi.symm)
  have hz := hu j (L.pos.trans_eq hj.symm)
  exact (L.low.trans L.top).ne ((hj.symm.trans hz).trans (hx.symm.trans hi))

theorem Orbit11Pattern.perm (K : Orbit11Pattern p k l m) (σ : Equiv.Perm (Fin n)) :
    Orbit11Pattern (p ∘ σ) k l m := by
  rcases K with ⟨hk,hl,hm,hp⟩|⟨x,y,z,L⟩
  · exact Or.inl ⟨hk,hl,hm,hp.perm σ⟩
  exact Or.inr ⟨_,_,_,L.perm σ⟩

theorem Orbit11Pattern.unique (K : Orbit11Pattern p k l m) (R : Orbit11Pattern p r s t) :
    k = r ∧ l = s ∧ m = t := by
  rcases K with ⟨hk,hl,hm,hp⟩|⟨x,y,z,L⟩ <;>
    rcases R with ⟨hr,hs,ht,hq⟩|⟨a,b,c,M⟩
  · exact ⟨(hp.index_unique hq hk hr).1,hl.trans hs.symm,hm.trans ht.symm⟩
  · exact (M.not_uniform hp).elim
  · exact (L.not_uniform hq).elim
  obtain ⟨h₁,h₂,h₃,_⟩ := L.identify M 2
  exact ⟨h₁,h₂,h₃⟩

theorem Orbit11Strip.pattern (S : Orbit11Strip upper n k l m h)
    (ha : 1 < α) (hu : u ∈ Ioo (0:ℝ) 1) :
    Orbit11Pattern (orbit11Point α h u S.1) k l m := by
  rcases S.2.2 with ⟨hm,hl,he⟩|⟨hm,lo,hi,_⟩
  · rw [orbit11Point,if_pos hm]
    have hn := S.1
    obtain ⟨_,ht⟩ := (orbit11_uniform_iff (p := orbit11Uniform n k) ha S.2.1).mpr
      ⟨by omega,he,rfl⟩
    exact Or.inl ⟨S.2.1,hl,hm,ht⟩
  have H : Orbit11Shape k l m u := ⟨S.2.1,hm,hu.1,hu.2⟩
  obtain ⟨hz,hy,hx⟩ := H.ordered (H.scale ha lo hi).1
  rw [orbit11Point,if_neg hm.ne',orbit11_direct_eq H ha lo hi]
  exact Or.inr ⟨_,_,_,(Orbit11Block.canon S.1).levels S.2.1 hm hz hy hx⟩

theorem orbit11_pattern_iff [NeZero n] (ha : 1 < α) :
    (∃ q : Fin n → ℝ, Orbit11Opt upper α h q ∧ Orbit11Pattern q k l m) ↔
      Orbit11Strip upper n k l m h ∧ 0 < orbit11Depth upper n k l m α h 0 1 := by
  constructor
  · rintro ⟨q,hq,hp⟩
    obtain ⟨r,s,t,S,v,hv,he,σ,rfl⟩ := (orbit11_opt_iff ha).mp hq
    obtain ⟨hk,hl,hm⟩ := hp.unique ((S.pattern ha hv).perm σ)
    rw [hk,hl,hm]
    exact ⟨S,(S.has_winner ha le_rfl le_rfl).mpr ⟨v,hv,he⟩⟩
  rintro ⟨S,ht⟩
  obtain ⟨hu,hp,_⟩ := S.winner ha le_rfl le_rfl ht
  exact ⟨_,hp,S.pattern ha hu⟩

end Selection
