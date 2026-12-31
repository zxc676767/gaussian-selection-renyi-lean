import Orbit11Dimension

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h : ℝ} {p : Fin n → ℝ}

theorem Orbit11Pattern.three (hp : Orbit11Pattern p k l m) (hl : 0 < l) :
    (positiveMasses p).card = 3 := by
  rcases hp with ⟨_,h,_⟩|⟨x,y,z,L⟩
  · exact (hl.ne' h).elim
  exact L.three hl

theorem Orbit11Pattern.size (hp : Orbit11Pattern p k l m) :
    (positiveSupport p).card = k+l+m := by
  rcases hp with ⟨_,hl,hm,h⟩|⟨x,y,z,L⟩
  · rw [h.support_card,hl,hm,Nat.add_zero]
  exact L.size

variable [NeZero n]

def Orbit11Exception (n : ℕ) [NeZero n] (α h : ℝ) :=
  ∃ q : Fin n → ℝ, Orbit11Opt false α h q ∧ 2 < (positiveMasses q).card

theorem orbit11_exception_iff (ha : 1 < α) :
    Orbit11Exception n α h ↔
      ∃ l : ℕ, 0 < l ∧ 1+l+1 ≤ n ∧
        ∃ q : Fin n → ℝ, Orbit11Opt false α h q ∧ Orbit11Pattern q 1 l 1 := by
  constructor
  · rintro ⟨p,hop,h3⟩
    obtain ⟨hp,he,hm⟩ := hop
    have hl : IsLocalMinOn gaussianWidth (full10Face α h p) p := by
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact isMinOn_iff.mp hm q ⟨hq.1,hq.2.1⟩
    obtain ⟨hc,hr⟩ := (theorem21 ha hp he).minimum hl
    obtain ⟨k,l,m,x,y,z,hpos,L⟩ := orbit11_three hp (le_antisymm hc h3)
    have hw := L.row (upper := false) hr
    simp only [Orbit11Row,Bool.false_eq_true,if_false] at hw
    obtain ⟨hk,hm'⟩ := hw.2 hpos
    subst k m
    exact ⟨l,hpos,L.bound,p,⟨hp,he,hm⟩,Or.inr ⟨x,y,z,L⟩⟩
  rintro ⟨l,hl,_,q,hq,hp⟩
  exact ⟨q,hq,by rw [hp.three hl]; decide⟩

theorem orbit11_exception_test (ha : 1 < α) :
    Orbit11Exception n α h ↔
      ∃ l : ℕ, 0 < l ∧ 1+l+1 ≤ n ∧
        Orbit11Strip false n 1 l 1 h ∧ 0 < orbit11Depth false n 1 l 1 α h 0 1 := by
  simp only [orbit11_exception_iff ha,orbit11_pattern_iff ha]

theorem orbit11_middle_exception (hl : 1.1 ≤ α) (hu : α ≤ 1.25)
    (hx : Orbit11Exception n α h) :
    3 ≤ n ∧ binary10Edge α binary10C < h ∧ h < log 3 ∧
      ∃ q : Fin n → ℝ, Orbit11Opt false α h q ∧ Orbit11Pattern q 1 1 1 := by
  have ha : 1 < α := by linarith only [hl]
  obtain ⟨l,hl',hn,q,hq,hp⟩ := (orbit11_exception_iff ha).mp hx
  obtain ⟨hq₁,hq₂,hm⟩ := hq
  have h3 : 2 < (positiveMasses q).card := by rw [hp.three hl']; decide
  have hloc : IsLocalMinOn gaussianWidth (full10Face α h q) q := by
    filter_upwards [self_mem_nhdsWithin] with p hq
    exact isMinOn_iff.mp hm p ⟨hq.1,hq.2.1⟩
  have hw : ¬(4 ≤ (positiveSupport q).card ∨ h ≤ binary10Edge α binary10C ∨ log 3 ≤ h) :=
    fun H => h3.not_le (whole10_mid_two hl hu hq₁ hq₂ H hloc)
  rw [hp.size] at hw
  have h₁ : ¬4 ≤ 1+l+1 := fun H => hw (Or.inl H)
  have h₂ : l = 1 := by omega
  subst l
  exact ⟨hn,lt_of_not_ge (fun h => hw (Or.inr (Or.inl h))),
    lt_of_not_ge (fun h => hw (Or.inr (Or.inr h))),q,⟨hq₁,hq₂,hm⟩,hp⟩

theorem orbit11_middle_test (hl : 1.1 ≤ α) (hu : α ≤ 1.25) :
    Orbit11Exception n α h ↔
      3 ≤ n ∧ binary10Edge α binary10C < h ∧ h < log 3 ∧
      Orbit11Strip false n 1 1 1 h ∧ 0 < orbit11Depth false n 1 1 1 α h 0 1 := by
  have ha : 1 < α := by linarith only [hl]
  constructor
  · intro hx
    obtain ⟨hn,h₁,h₂,hr⟩ := orbit11_middle_exception hl hu hx
    exact ⟨hn,h₁,h₂,(orbit11_pattern_iff ha).mp hr⟩
  rintro ⟨hn,_,_,hr⟩
  exact (orbit11_exception_test ha).mpr ⟨1,by decide,hn,hr⟩

theorem orbit11_middle_to_three (hl : 1.1 ≤ α) (hu : α ≤ 1.25)
    (hx : Orbit11Exception n α h) : Orbit11Exception 3 α h := by
  have ha : 1 < α := by linarith only [hl]
  obtain ⟨hn,_,_,hr⟩ := orbit11_middle_exception hl hu hx
  exact (orbit11_exception_iff ha).mpr
    ⟨1,by decide,le_rfl,orbit11_min_row_transfer ha le_rfl hn hr⟩

/-- One scalar integral test for the absence of three-level global
minima in every dimension at the given order and entropy. -/
theorem orbit11_middle_all (hl : 1.1 ≤ α) (hu : α ≤ 1.25) :
    (∀ (d : ℕ) [NeZero d], ¬Orbit11Exception d α h) ↔
      ¬(binary10Edge α binary10C < h ∧ h < log 3 ∧
        Orbit11Strip false 3 1 1 1 h ∧ 0 < orbit11Depth false 3 1 1 1 α h 0 1) := by
  constructor
  · intro hall hbad
    exact hall 3 ((orbit11_middle_test hl hu).mpr ⟨le_rfl,hbad⟩)
  intro hnone d _ hd
  exact hnone ((orbit11_middle_test hl hu).mp (orbit11_middle_to_three hl hu hd)).2

end Selection
