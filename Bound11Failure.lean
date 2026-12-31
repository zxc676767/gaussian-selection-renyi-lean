import Bound11Global

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

open SharpGap
variable {α h : ℝ}

theorem bound11_entropy_window (ha : 1 < α) (ht : α < triadOrder) :
    0 < bound11Floor α ∧ bound11Floor α < log 3 :=
  ⟨(log_pos (by norm_num : (1:ℝ) < 2)).trans (bound11_almost ha ht),
    sub_lt_self _ (div_pos (sq_pos_of_pos (sub_pos.mpr ht)) (by norm_num))⟩

theorem bound11_failure (ha : 1 < α) (ht : α < triadOrder)
    (hh : bound11Floor α ≤ h) (hu : h < log 3) :
    ∃ p q : Fin 3 → ℝ,
      (Law p ∧ entropy α p = h ∧ smallEnd p ∧
        IsMaxOn gaussianWidth {r | Law r ∧ entropy α r = h} p ∧ ¬rankUpper p) ∧
      (Law q ∧ entropy α q = h ∧ rankUpper q ∧
        IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} q ∧ ¬smallEnd q) ∧
      gaussianWidth q < gaussianWidth p := by
  have hl : h ∈ Icc 0 (log (↑(3:ℕ))) :=
    ⟨(bound11_entropy_window ha ht).1.le.trans hh,by simpa using hu.le⟩
  obtain ⟨q,p,hq,eq,hp,ep,hb⟩ := gaussianWidth_extrema ha hl
  have hm : IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} q :=
    isMinOn_iff.mpr fun r hr => (hb r hr.1 hr.2).1
  have hm' : IsMaxOn gaussianWidth {r | Law r ∧ entropy α r = h} p :=
    isMaxOn_iff.mpr fun r hr => (hb r hr.1 hr.2).2
  have hs := bound11_max_shape ha ht hh hp ep hm'
  have hr := bound11_min_shape ha ht hh hq eq hm
  exact ⟨p,q,⟨hp,ep,hs,hm',fun hf => bound11_separate ha hp (bound11_full ha ht hh hp ep)
      (ep.trans_lt hu) hf hs⟩,
    ⟨hq,eq,hr,hm,bound11_separate ha hq (bound11_full ha ht hh hq eq) (eq.trans_lt hu) hr⟩,
    bound11_reversal_strict ha ht hh hu hp ep hs hq eq hr⟩

end Selection
