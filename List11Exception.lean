import List11Support

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

variable {n d : ℕ} [NeZero n] [NeZero d] {α h : ℝ}

theorem list11_exception (ha : 1 < α) (hd : List11Dichotomy n α h) :
    Orbit11Exception n α h ↔ 3 ≤ n ∧ Orbit11Exception 3 α h ∧
      orbit11Answer false n α h = orbit11Answer false 3 α h := by
  constructor
  · intro hex
    obtain ⟨l,hl,hn,p,hp,ht⟩ := (orbit11_exception_iff ha).mp hex
    have hc := (hd p hp).resolve_left (by rw [ht.three hl]; decide)
    obtain ⟨_,_,he⟩ := list11_three ha hp hc
    have hw := orbit11_min_answer ha hp.1 hp.2.1 hp.2.2
    rw [ht.size] at hc
    have he' : l = 1 := by omega
    subst l
    exact ⟨hn,(orbit11_exception_iff ha).mpr
      ⟨1,by decide,le_rfl,orbit11_min_row_transfer ha le_rfl hn ⟨p,hp,ht⟩⟩,hw.trans he.symm⟩
  rintro ⟨hn,hex,eq⟩
  obtain ⟨l,hl,hr,S,ht⟩ := (orbit11_exception_test ha).mp hex
  obtain ⟨u,hu,hw⟩ := (S.has_winner ha le_rfl le_rfl).mp ht
  have T := S.change (hr.trans hn)
  exact (orbit11_exception_test ha).mpr ⟨l,hl,T.1,T,
    (T.has_winner ha le_rfl le_rfl).mpr ⟨u,hu,hw.trans eq.symm⟩⟩

theorem list11_prefix (ha : 1 < α) (hd : List11Dichotomy n α h)
    (hl : 3 ≤ d) (hu : d ≤ n) (hex : Orbit11Exception n α h) :
    Orbit11Exception d α h := by
  obtain ⟨_,he,eq⟩ := (list11_exception ha hd).mp hex
  obtain ⟨l,hpos,hr,S,ht⟩ := (orbit11_exception_test ha).mp he
  obtain ⟨u,hv,hw⟩ := (S.has_winner ha le_rfl le_rfl).mp ht
  have T := S.change (hr.trans hl)
  have hw' := (T.change (T.1.trans hu)).min_transfer ha T.1 hu hv (hw.trans eq.symm)
  exact (orbit11_exception_test ha).mpr ⟨l,hpos,T.1,T,
    (T.has_winner ha le_rfl le_rfl).mpr ⟨u,hv,hw'⟩⟩

end Selection
