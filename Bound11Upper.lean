import Bound11Support

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

open SharpGap
variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {α h : ℝ}

theorem bound11_upper_min_shape (hs : Slide11Span (-30000000) 30000000) (ha : 1.23 ≤ α)
    (hh : log 3 ≤ h) (hp : Law p) (he : entropy α p = h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) : smallEnd p := by
  by_cases hn : (positiveSupport p).card = 3
  swap
  · exact bound11_other_min hs ha hp he hm hn
  have hα : 1 < α := by linarith
  have heq := (entropy_eq_log_support_iff hp hα).mp
    (le_antisymm (entropy_le_log_support hp hα) (by rw [hn]; simpa using hh.trans_eq he.symm))
  have hc (i j : Fin n) (hi : 0 < p i) (hj : 0 < p j) : p i = p j :=
    (heq i (mem_positiveSupport.mpr hi)).trans (heq j (mem_positiveSupport.mpr hj)).symm
  apply smallEnd_of_no_repeat hp
  · exact rank_two_labels (x := ((positiveSupport p).card:ℝ)⁻¹) (y := 0)
      (fun i hi => Or.inl (heq i (mem_positiveSupport.mpr hi)))
  exact fun i _ k hi _ _ hik => hik.ne (hc i k hi (hi.trans hik))

theorem bound11_upper_min_iff (hs : Slide11Span (-30000000) 30000000) (ha : 1.23 ≤ α)
    (hh : log 3 ≤ h) (hp : Law p) (he : entropy α p = h) :
    IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p ↔ smallEnd p := by
  refine ⟨bound11_upper_min_shape hs ha hh hp he,fun hP => ?_⟩
  have hα : 1 < α := by linarith
  have hv := (entropy_attainable_iff (NeZero.pos n) hα h).mp ⟨p,hp,he⟩
  obtain ⟨q,_,hq,eq,_,_,hb⟩ := gaussianWidth_extrema hα hv
  have hm : IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} q :=
    isMinOn_iff.mpr fun r hr => (hb r hr.1 hr.2).1
  obtain ⟨h2,hr⟩ := smallEnd_no_repeat hP
  obtain ⟨h3,hu⟩ := smallEnd_no_repeat (bound11_upper_min_shape hs ha hh hq eq hm)
  obtain ⟨σ,hσ⟩ := min_left_orbit hα hp he h2 hr hq eq h3 hu
  have hw := (congrArg gaussianWidth hσ).trans (gaussianWidth_perm q σ)
  exact isMinOn_iff.mpr fun r h => hw.trans_le (isMinOn_iff.mp hm r h)

end Selection
