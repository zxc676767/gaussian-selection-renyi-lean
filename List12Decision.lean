import List12One

/-! Exact vector recovery from the table. Only the (1,1,1) row may
use a free angle. Its cost and angular test are independent of n. -/
noncomputable section
open Real Set
namespace Selection

variable {n : ℕ} {α h : ℝ} {p : Fin n → ℝ}

def List12Decision (α h : ℝ) (p : Fin n → ℝ) : Prop :=
  ∃ k l m, ∃ S : Orbit11Strip false n k l m h, ∃ u ∈ Ioo (0:ℝ) 1,
    ((l = 0 ∧ u = 1/2) ∨ (k = 1 ∧ l = 1 ∧ m = 1 ∧ List12Third α h)) ∧
    List12Win n α h (k+l+m) ∧
    orbit11Track k l m α h u = list12Cost α h (k+l+m) ∧
    ∃ σ : Equiv.Perm (Fin n), p = orbit11Point α h u S.1 ∘ σ

variable [NeZero n]

theorem list12_index (ha : 1 < α) (ho : Orbit11Opt false α h p) :
    ∃ I : Orbit11Index n, I.allowed false α h ∧
      orbit11Track I.k I.l I.m α h I.u = orbit11Answer false n α h ∧
      (positiveSupport p).card = I.k+I.l+I.m ∧
      ∃ σ : Equiv.Perm (Fin n), p = orbit11Point α h I.u I.bound ∘ σ := by
  obtain ⟨hp,he,hm⟩ := ho
  obtain ⟨I,hI,σ,eq⟩ := Orbit11Index.min_cover ha hp he hm
  obtain ⟨S,hu⟩ := I.strip hI.1
  obtain ⟨hq,hw⟩ := I.track ha hI.1
  refine ⟨I,hI.1,?_,?_,σ,?_⟩
  · rw [hw,orbit11_min_answer ha hp he hm,eq,gaussianWidth_perm,I.value ha hI.1]
  · rw [eq,orbit11_support_perm,←hq,S.size ha hu]
  rw [eq,hq]

theorem list12_decision_iff (ha : 1 < α) :
    Orbit11Opt false α h p ↔ List12Decision α h p := by
  constructor
  · intro ho
    obtain ⟨I,hI,hv,hr,he⟩ := list12_index ha ho
    obtain ⟨S,hu⟩ := I.strip hI
    have hw := (list12_win_iff ha).mpr ⟨p,ho,hr⟩
    refine ⟨_,_,_,S,_,hu,?_,hw,hv.trans (hw.value ha).symm,he⟩
    rcases Nat.eq_zero_or_pos I.l with hl|hl
    · exact Or.inl ⟨hl,I.fixed hI hl⟩
    obtain ⟨hk,hl',hm,ht,_⟩ := S.third12 ha hl hu hv
    exact Or.inr ⟨hk,hl',hm,ht⟩
  rintro ⟨_,_,_,S,u,hu,_,hw,he,heq⟩
  exact (orbit11_opt_iff ha).mpr ⟨_,_,_,S,u,hu,he.trans (hw.value ha),heq⟩

theorem list12_exception_iff (ha : 1 < α) :
    Orbit11Exception n α h ↔ List12Third α h ∧ List12Win n α h 3 := by
  constructor
  · rintro ⟨p,ho,hc⟩
    obtain ⟨I,hI,hv,hr,σ,he⟩ := list12_index ha ho
    obtain ⟨S,hu⟩ := I.strip hI
    have hl : 0 < I.l := by
      have hpat : Orbit11Pattern p I.k I.l I.m := by
        rw [he]
        exact (S.pattern ha hu).perm σ
      rcases hpat with ⟨_,_,_,ht⟩|⟨x,y,z,L⟩
      · exact (hc.not_le (smallEnd_no_repeat ⟨_,0,S.2.1,by decide,ht⟩).1).elim
      apply Nat.pos_of_ne_zero
      intro hzero
      have htwo : TwoPattern p I.k I.m := ⟨_,_,L.two hzero⟩
      obtain ⟨a,b,H⟩ := htwo
      exact hc.not_le (rank_two_labels (x := a) (y := b) (fun i hi =>
        (H.2.2.2.2 i).imp_right fun e => e.resolve_right hi.ne'))
    obtain ⟨hk,hl',hm,ht,_⟩ := S.third12 ha hl hu hv
    rw [hk,hl',hm] at hr
    exact ⟨ht,(list12_win_iff ha).mpr ⟨p,ho,hr⟩⟩
  rintro ⟨ht,hw⟩
  obtain ⟨hu,he⟩ := ht.strip.extract ha le_rfl le_rfl ht.2.2.2.2.2
  have S : Orbit11Strip false n 1 1 1 h := ht.strip.change hw.1.2.1
  have hw' := hw.value ha
  rw [list12Cost,if_pos ⟨rfl,ht⟩] at hw'
  have hp := (S.has_winner ha le_rfl le_rfl).mpr ⟨_,hu,he.trans hw'⟩
  exact (orbit11_exception_test ha).mpr ⟨1,by decide,S.1,S,hp⟩

end Selection
