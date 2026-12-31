import Bound11Separate

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

open SharpGap
variable {α h : ℝ} {p : Fin 3 → ℝ}

theorem bound11_min_shape (ha : 1 < α) (ht : α < triadOrder) (hh : bound11Floor α ≤ h)
    (hp : Law p) (he : entropy α p = h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) : rankUpper p := by
  have hn := bound11_full ha ht hh hp he
  apply bound11_reverse_min ha ht hh hp he (support_all_iff.mpr hn) hn
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact isMinOn_iff.mp hm q ⟨hq.1,hq.2.1⟩

theorem bound11_max_shape (ha : 1 < α) (ht : α < triadOrder) (hh : bound11Floor α ≤ h)
    (hp : Law p) (he : entropy α p = h)
    (hm : IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) : smallEnd p := by
  apply bound11_reverse_max ha ht hh hp he (bound11_full ha ht hh hp he)
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact isMaxOn_iff.mp hm q ⟨hq.1,hq.2.1⟩

theorem bound11_reverse_min_iff (ha : 1 < α) (ht : α < triadOrder) (hh : bound11Floor α ≤ h)
    (hp : Law p) (he : entropy α p = h) :
    IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p ↔ rankUpper p := by
  refine ⟨bound11_min_shape ha ht hh hp he,fun hs => ?_⟩
  have hl := (entropy_attainable_iff (NeZero.pos 3) ha h).mp ⟨p,hp,he⟩
  obtain ⟨q,_,hq,eq,_,_,hb⟩ := gaussianWidth_extrema ha hl
  have hm : IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} q :=
    isMinOn_iff.mpr fun r hr => (hb r hr.1 hr.2).1
  have hf := support_all_iff.mpr (bound11_full ha ht hh hp he)
  have hg := support_all_iff.mpr (bound11_full ha ht hh hq eq)
  obtain ⟨h2,hu⟩ := bound11_min_shape ha ht hh hq eq hm
  obtain ⟨σ,hσ⟩ := near_orbit_hi ha hp hq (he.trans eq.symm) hf hg hs.1 h2 hs.2 hu
  have hw := (congrArg gaussianWidth hσ).trans (gaussianWidth_perm q σ)
  exact isMinOn_iff.mpr fun r h => hw.trans_le (isMinOn_iff.mp hm r h)

theorem bound11_reverse_max_iff (ha : 1 < α) (ht : α < triadOrder) (hh : bound11Floor α ≤ h)
    (hp : Law p) (he : entropy α p = h) :
    IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p ↔ smallEnd p := by
  refine ⟨bound11_max_shape ha ht hh hp he,fun hs => ?_⟩
  have hl := (entropy_attainable_iff (NeZero.pos 3) ha h).mp ⟨p,hp,he⟩
  obtain ⟨_,q,_,_,hq,eq,hb⟩ := gaussianWidth_extrema ha hl
  have hm : IsMaxOn gaussianWidth {r | Law r ∧ entropy α r = h} q :=
    isMaxOn_iff.mpr fun r hr => (hb r hr.1 hr.2).2
  obtain ⟨h2,hr⟩ := smallEnd_no_repeat hs
  obtain ⟨h3,hu⟩ := smallEnd_no_repeat (bound11_max_shape ha ht hh hq eq hm)
  obtain ⟨σ,hσ⟩ := min_left_orbit ha hp he h2 hr hq eq h3 hu
  have hw := (congrArg gaussianWidth hσ).trans (gaussianWidth_perm q σ)
  exact isMaxOn_iff.mpr fun r h => (isMaxOn_iff.mp hm r h).trans_eq hw.symm

theorem bound11_reversal_strict (ha : 1 < α) (ht : α < triadOrder) (hh : bound11Floor α ≤ h)
    (hu : h < log 3) {q : Fin 3 → ℝ}
    (hp : Law p) (he : entropy α p = h) (hs : smallEnd p)
    (hq : Law q) (eq : entropy α q = h) (hr : rankUpper q) :
    gaussianWidth q < gaussianWidth p := by
  have hm := (bound11_reverse_min_iff ha ht hh hq eq).mpr hr
  refine lt_of_le_of_ne (isMinOn_iff.mp hm p ⟨hp,he⟩) fun hwe => ?_
  have hm' : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p := isMinOn_iff.mpr fun r h => hwe.symm.trans_le (isMinOn_iff.mp hm r h)
  exact bound11_separate ha hp (bound11_full ha ht hh hp he) (he.trans_lt hu)
    (bound11_min_shape ha ht hh hp he hm') hs

end Selection
