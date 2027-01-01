import List12Pure

/-! The maximum has a finite table of multiplicities with one exact
integral test per row. A row may have more than one winning angle.
An explicit representative is available in every winning open
subinterval. The lower table needs only its endpoint entries under
the two-mass hypothesis. -/
noncomputable section
open Real Set
namespace Selection

variable {n k l m : ℕ} {p : Fin n → ℝ} {α h a b : ℝ}

open Classical in
def list12UpperRows (n : ℕ) (h : ℝ) : Finset (ℕ × ℕ × ℕ) :=
  let R := Finset.range (n+1)
  (R ×ˢ R ×ˢ R).filter (fun r => Orbit11Strip true n r.1 r.2.1 r.2.2 h)

theorem list12_upper_row :
    (k,l,m) ∈ list12UpperRows n h ↔ Orbit11Strip true n k l m h := by
  classical
  simp only [list12UpperRows,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  refine ⟨fun h => h.2,fun S => ⟨?_,S⟩⟩
  have ht := S.1
  exact ⟨by omega,by omega,by omega⟩

def list12UpperValue (n : ℕ) (α h : ℝ) :=
  orbit11Decode (orbit11Length fun t => ∃ r ∈ list12UpperRows n h,
    0 < orbit11Length fun u => t < orbit11Encoded true r.1 r.2.1 r.2.2 α h u)

theorem list12_upper_value :
    list12UpperValue n α h = orbit11Answer true n α h := by
  unfold list12UpperValue
  change _ = orbit11Decode (orbit11Length (orbit11Detected true n α h))
  apply congrArg orbit11Decode
  apply congrArg orbit11Length
  ext t
  constructor
  · rintro ⟨⟨i,j,r⟩,h1,h2⟩
    exact ⟨i,j,r,list12_upper_row.mp h1,h2⟩
  rintro ⟨i,j,r,h1,h2⟩
  exact ⟨(i,j,r),list12_upper_row.mpr h1,h2⟩

open Classical in
def list12UpperHits (n : ℕ) (α h a b : ℝ) :=
  (list12UpperRows n h).filter
    (fun r => 0 < orbit11Depth true n r.1 r.2.1 r.2.2 α h a b)

theorem list12_upper_hit (ha : 1 < α) (ha0 : 0 ≤ a) (hb : b ≤ 1) :
    (k,l,m) ∈ list12UpperHits n α h a b ↔
      Orbit11Strip true n k l m h ∧ ∃ u ∈ Ioo a b,
        orbit11Track k l m α h u = list12UpperValue n α h := by
  classical
  rw [list12UpperHits,Finset.mem_filter,list12_upper_row,list12_upper_value]
  exact and_congr_right (fun S => S.has_winner ha ha0 hb)

variable [NeZero n]

theorem list12_upper_witness (ha : 1 < α) (ha0 : 0 ≤ a) (hb : b ≤ 1)
    (ht : (k,l,m) ∈ list12UpperHits n α h a b) :
    ∃ S : Orbit11Strip true n k l m h,
      let u := orbit11Angle true n k l m α h a b
      u ∈ Ioo a b ∧ Orbit11Opt true α h (orbit11Point α h u S.1) := by
  classical
  rw [list12UpperHits,Finset.mem_filter,list12_upper_row] at ht
  obtain ⟨S,hS⟩ := ht
  obtain ⟨hu,he⟩ := S.extract ha ha0 hb hS
  have hu' : orbit11Angle true n k l m α h a b ∈ Ioo 0 1 :=
    ⟨ha0.trans_lt hu.1,hu.2.trans_le hb⟩
  exact ⟨S,hu,(orbit11_opt_iff ha).mpr ⟨k,l,m,S,_,hu',he,Equiv.refl _,rfl⟩⟩

theorem list12_upper_all (ha : 1 < α) :
    Orbit11Opt true α h p ↔
      ∃ k l m, (k,l,m) ∈ list12UpperHits n α h 0 1 ∧
        ∃ S : Orbit11Strip true n k l m h, ∃ u ∈ Ioo (0:ℝ) 1,
          orbit11Track k l m α h u = list12UpperValue n α h ∧
          ∃ σ : Equiv.Perm (Fin n), p = orbit11Point α h u S.1 ∘ σ := by
  constructor
  · intro ho
    obtain ⟨i,j,r,S,u,hu,he,hp⟩ := (orbit11_opt_iff ha).mp ho
    have hv := he.trans list12_upper_value.symm
    exact ⟨i,j,r,(list12_upper_hit ha le_rfl le_rfl).mpr ⟨S,u,hu,hv⟩,S,u,hu,hv,hp⟩
  rintro ⟨i,j,r,_,S,u,hu,he,hp⟩
  exact (orbit11_opt_iff ha).mpr ⟨i,j,r,S,u,hu,he.trans list12_upper_value,hp⟩

theorem list12_finite_values (H : List12PureHyp n α h) (ha : 1 < α)
    (hh : h ∈ Icc 0 (log n)) :
    ∃ m ∈ list12Values n α h, (∀ y ∈ list12Values n α h, m ≤ y) ∧
      ∀ q : Fin n → ℝ, Law q → entropy α q = h →
        ((IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} q ↔ gaussianWidth q = m) ∧
        (IsMaxOn gaussianWidth {r | Law r ∧ entropy α r = h} q ↔
          gaussianWidth q = list12UpperValue n α h)) := by
  obtain ⟨hm,hl⟩ := list12_pure_value H ha hh
  refine ⟨_,hm,fun _ h => hl h,?_⟩
  intro q hq he
  rw [list12_upper_value]
  exact ⟨orbit11_min_test ha hq he,orbit11_max_test ha hq he⟩

end Selection
