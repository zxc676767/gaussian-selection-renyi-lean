import List11Reduce

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

variable {n r : ℕ} [NeZero n] {p : Fin n → ℝ} {α h : ℝ}

theorem list11_anchor (ha : 1 < α) (hn : 3 ≤ n) (he : h ∈ Icc 0 (log 3))
    (hd : List11Dichotomy n α h) :
    List11Below n α h (orbit11Answer false 3 α h) ↔
      orbit11Answer false n α h = orbit11Answer false 3 α h := by
  have he3 : h ∈ Icc 0 (log (↑(3:ℕ))) := by simpa using he
  have hn' : h ∈ Icc 0 (log n) := ⟨he.1,he3.2.trans (log_le_log (by norm_num)
    (by exact_mod_cast hn))⟩
  rw [list11_below ha hn' hd]
  exact ⟨fun hq => le_antisymm (orbit11_min_mono ha he3 hn) hq,fun e => e.ge⟩

theorem list11_support (ha : 1 < α) (hd : List11Dichotomy n α h) :
    r ∈ Orbit11Supports false n α h ↔
      (∃ q ∈ reg8List n α h, (positiveSupport q).card = r ∧
        List11Below n α h (gaussianWidth q)) ∨
      (r = 3 ∧ 3 ≤ n ∧ h ∈ Icc 0 (log 3) ∧
        3 ∈ Orbit11Supports false 3 α h ∧ List11Below n α h (orbit11Answer false 3 α h)) := by
  rw [orbit11_supports_iff ha]
  constructor
  · rintro ⟨p,ho,rfl⟩
    rcases hd p ho with h2|h3
    · obtain ⟨q,hq,σ,rfl⟩ := list11_sorted ha ho h2
      have hb := ((list11_test ha hd).mp ho).2.2
      rw [gaussianWidth_perm] at hb
      exact Or.inl ⟨q,hq,(orbit11_support_perm q σ).symm,hb⟩
    obtain ⟨hn,he,hw⟩ := list11_three ha ho h3
    have hh : h ∈ Icc 0 (log 3) := ⟨(entropy_nonneg ho.1 ha).trans_eq ho.2.1,he⟩
    have eq := (orbit11_min_answer ha ho.1 ho.2.1 ho.2.2).trans hw.symm
    refine Or.inr ⟨h3,hn,hh,?_,(list11_anchor ha hn hh hd).mpr eq⟩
    obtain ⟨k,l,m,S,u,hu,ht,σ,rfl⟩ := (orbit11_opt_iff ha).mp ho
    rw [orbit11_support_perm,S.size ha hu] at h3
    exact ⟨k,l,m,S.change h3.le,h3,
      ((S.change h3.le).has_winner ha le_rfl le_rfl).mpr ⟨u,hu,ht.trans eq⟩⟩
  rintro (⟨q,hq,hc,hb⟩|⟨rfl,hn,he,⟨k,l,m,S,hm,ht⟩,hb⟩)
  · exact ⟨q,(list11_test ha hd).mpr ⟨hq.1.1,hq.1.2.1,hb⟩,hc⟩
  have eq := (list11_anchor ha hn he hd).mp hb
  obtain ⟨u,hu,hw⟩ := (S.has_winner ha le_rfl le_rfl).mp ht
  let T := S.change (S.1.trans hn)
  refine ⟨orbit11Point α h u T.1,(orbit11_opt_iff ha).mpr ?_,(T.size ha hu).trans hm⟩
  exact ⟨_,_,_,T,u,hu,hw.trans eq.symm,Equiv.refl _,rfl⟩

end Selection
