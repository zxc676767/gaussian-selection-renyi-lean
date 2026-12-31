import Orbit11Pattern

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n d k l m : ℕ} {α h : ℝ} {upper : Bool}

theorem Orbit11Strip.change (S : Orbit11Strip upper n k l m h) (hd : k+l+m ≤ d) :
    Orbit11Strip upper d k l m h := ⟨hd,S.2⟩

variable [NeZero n] [NeZero d]

theorem orbit11_min_achieved (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) :
    ∃ q : Fin n → ℝ, Orbit11Opt false α h q := by
  obtain ⟨q,_,hp,he,_,_,hb⟩ := gaussianWidth_extrema ha hh
  exact ⟨q,hp,he,isMinOn_iff.mpr fun r hr => (hb r hr.1 hr.2).1⟩

theorem orbit11_max_achieved (ha : 1 < α) (hh : h ∈ Icc 0 (log n)) :
    ∃ q : Fin n → ℝ, Orbit11Opt true α h q := by
  obtain ⟨_,q,_,_,hp,he,hb⟩ := gaussianWidth_extrema ha hh
  exact ⟨q,hp,he,isMaxOn_iff.mpr fun r hr => (hb r hr.1 hr.2).2⟩

theorem orbit11_min_bound {p : Fin n → ℝ} (ha : 1 < α) (hp : Law p)
    (he : entropy α p = h) : orbit11Answer false n α h ≤ gaussianWidth p := by
  obtain ⟨r,hr,hr',hm⟩ := orbit11_min_achieved (n := n) ha
    ⟨(entropy_nonneg hp ha).trans_eq he,he.symm.trans_le (entropy_le_log hp ha)⟩
  rw [orbit11_min_answer ha hr hr' hm]
  exact isMinOn_iff.mp hm p ⟨hp,he⟩

theorem orbit11_max_bound {p : Fin n → ℝ} (ha : 1 < α) (hp : Law p)
    (he : entropy α p = h) : gaussianWidth p ≤ orbit11Answer true n α h := by
  obtain ⟨r,hr,hr',hm⟩ := orbit11_max_achieved (n := n) ha
    ⟨(entropy_nonneg hp ha).trans_eq he,he.symm.trans_le (entropy_le_log hp ha)⟩
  rw [orbit11_max_answer ha hr hr' hm]
  exact isMaxOn_iff.mp hm p ⟨hp,he⟩

theorem orbit11_min_mono (ha : 1 < α) (hh : h ∈ Icc 0 (log d)) (hn : d ≤ n) :
    orbit11Answer false n α h ≤ orbit11Answer false d α h := by
  obtain ⟨p,hp⟩ := orbit11_min_achieved ha hh
  obtain ⟨k,l,m,S,u,hu,hw,_⟩ := (orbit11_opt_iff ha).mp hp
  obtain ⟨hq,he,hv⟩ := (S.change (S.1.trans hn)).feasible ha hu
  exact (orbit11_min_bound ha hq he).trans_eq (hv.trans hw)

theorem orbit11_max_mono (ha : 1 < α) (hh : h ∈ Icc 0 (log d)) (hn : d ≤ n) :
    orbit11Answer true d α h ≤ orbit11Answer true n α h := by
  obtain ⟨p,hp⟩ := orbit11_max_achieved ha hh
  obtain ⟨k,l,m,S,u,hu,hw,_⟩ := (orbit11_opt_iff ha).mp hp
  obtain ⟨hq,he,hv⟩ := (S.change (S.1.trans hn)).feasible ha hu
  exact (hv.trans hw).symm.trans_le (orbit11_max_bound ha hq he)

theorem orbit11_max_strict (ha : 1 < α) (hh : 0 < h) (hu : h ≤ log d) (hn : d < n) :
    orbit11Answer true d α h < orbit11Answer true n α h := by
  apply (orbit11_max_mono ha ⟨hh.le,hu⟩ hn.le).lt_of_ne
  intro heq
  obtain ⟨p,hp⟩ := orbit11_max_achieved (n := d) ha ⟨hh.le,hu⟩
  obtain ⟨k,l,m,S,u,hu',hw,_⟩ := (orbit11_opt_iff ha).mp hp
  have T := S.change (S.1.trans hn.le)
  obtain ⟨hq,he,hv⟩ := T.feasible ha hu'
  have hm := (orbit11_max_test ha hq he).mpr (hv.trans (hw.trans heq))
  have hpos := gaussian_max_full_support hq ha hh he hm
  have hsup : positiveSupport (orbit11Point α h u T.1) = Finset.univ := by
    ext i
    exact iff_of_true (mem_positiveSupport.mpr (hpos i)) (Finset.mem_univ i)
  have hs := T.size ha hu'
  rw [hsup,Finset.card_univ,Fintype.card_fin] at hs
  exact hn.not_le (hs.trans_le S.1)

theorem Orbit11Strip.min_transfer (ha : 1 < α) (S : Orbit11Strip false n k l m h)
    (hr : k+l+m ≤ d) (hn : d ≤ n) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1)
    (hw : orbit11Track k l m α h u = orbit11Answer false n α h) :
    orbit11Track k l m α h u = orbit11Answer false d α h := by
  obtain ⟨hp,he,hv⟩ := (S.change hr).feasible ha hu
  have hh : h ∈ Icc 0 (log d) :=
    ⟨(entropy_nonneg hp ha).trans_eq he,he.symm.trans_le (entropy_le_log hp ha)⟩
  exact le_antisymm (hw.trans_le (orbit11_min_mono ha hh hn))
    ((orbit11_min_bound ha hp he).trans_eq hv)

theorem orbit11_min_row_transfer (ha : 1 < α) (hr : k+l+m ≤ d) (hn : d ≤ n)
    (hw : ∃ q : Fin n → ℝ, Orbit11Opt false α h q ∧ Orbit11Pattern q k l m) :
    ∃ q : Fin d → ℝ, Orbit11Opt false α h q ∧ Orbit11Pattern q k l m := by
  obtain ⟨S,ht⟩ := (orbit11_pattern_iff ha).mp hw
  obtain ⟨u,hu,he⟩ := (S.has_winner ha le_rfl le_rfl).mp ht
  exact (orbit11_pattern_iff ha).mpr ⟨S.change hr,
    ((S.change hr).has_winner ha le_rfl le_rfl).mpr
      ⟨u,hu,S.min_transfer ha hr hn hu he⟩⟩

end Selection
