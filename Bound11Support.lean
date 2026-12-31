import Bound11Peaks
import Bound11Global
import Slide11Phase

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

open Finset SharpGap
variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {α h : ℝ}

theorem bound11_peak_min (ha : 1 < α) (ht : α < triadOrder) (hh : bound11Floor α ≤ h)
    (hp : Law p) (he : entropy α p = h) (hn : (positiveSupport p).card = 3)
    (hm : IsLocalMinOn gaussianWidth (full10Face α h p) p) : bound11Peak p := by
  obtain ⟨v,hs⟩ := full10_face_solution ha hp he (full10_local_stationary ha hp (Or.inl hm))
  obtain ⟨k,hk,hl⟩ := exists_min_image (positiveSupport p) p (card_pos.mp (support_pos hp))
  have hk' := mem_positiveSupport.mp hk
  by_contra hu
  obtain ⟨i,j,hkj,hji,hne⟩ :=
    bound11_peak_pair (fun l h => hl l (mem_positiveSupport.mpr h)) hk' hu
  have hj := hk'.trans hkj
  have hr := sharp9_below hp hn (hj.trans_le hji) hj hk' hne
    (fun h => hkj.ne (congrArg p h.symm)) (hs.rank_le ha hj hji)
    (hs.ordered ha hk' hkj).le (hs.ordered ha hk' (hkj.trans_le hji))
    ha (hs.bound11_span ha ht hh hn hk' (hkj.trans_le hji))
  exact (not_lt_of_ge (hs.bound11_min_split ha hk' hkj hji hne hm)) (sub_neg.mp hr)

theorem bound11_other_min (hs : Slide11Span (-30000000) 30000000) (ha : 1.23 ≤ α)
    (hp : Law p) (he : entropy α p = h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p)
    (hn : (positiveSupport p).card ≠ 3) : smallEnd p :=
  slide11_rank_min ha hs hp he hm (fun h => (hn h).elim)

theorem bound11_low_dim (hs : Slide11Span (-30000000) 30000000) (ha : 1.23 ≤ α)
    (hp : Law p) (he : entropy α p = h) (hl : h ≤ log 3)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    (positiveSupport p).card ≤ 3 := by
  by_contra! hn
  have hα : 1 < α := by linarith
  have hP := bound11_other_min hs ha hp he hm hn.ne'
  obtain ⟨h2,hr⟩ := smallEnd_no_repeat hP
  obtain ⟨hN,_⟩ := min_left_label hα hp he h2 hr
  rw [hN] at hn
  exact hn.not_le ((Nat.ceil_le).mpr (by norm_num; exact (exp_le_exp.mpr hl).trans_eq (exp_log (by norm_num))))

theorem bound11_low_label (hs : Slide11Span (-30000000) 30000000) (ha : 1.23 ≤ α)
    (ht : α < triadOrder) (hh : bound11Floor α ≤ h) (hl : h < log 3)
    (hp : Law p) (he : entropy α p = h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    TwoPattern p 1 2 := by
  have hα : 1 < α := by linarith
  have hn : (positiveSupport p).card = 3 := by
    have hu := bound11_low_dim hs ha hp he hl.le hm
    by_contra hf
    have hb : ((positiveSupport p).card : ℝ) ≤ 2 := by exact_mod_cast (by omega : (positiveSupport p).card ≤ 2)
    exact (bound11_almost hα ht).not_le (hh.trans (he.symm.trans_le ((entropy_le_log_support hp hα).trans
      (log_le_log (Nat.cast_pos.mpr (support_pos hp)) hb))))
  apply bound11_peak_pattern hα hp hn (he.trans_lt hl)
  apply bound11_peak_min hα ht hh hp he hn
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact isMinOn_iff.mp hm q ⟨hq.1,hq.2.1⟩

theorem bound11_low_iff (hs : Slide11Span (-30000000) 30000000) (ha : 1.23 ≤ α)
    (ht : α < triadOrder) (hh : bound11Floor α ≤ h) (hl : h < log 3)
    (hp : Law p) (he : entropy α p = h) :
    IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p ↔ TwoPattern p 1 2 := by
  refine ⟨bound11_low_label hs ha ht hh hl hp he,fun hP => ?_⟩
  have hα : 1 < α := by linarith
  have hv := (entropy_attainable_iff (NeZero.pos n) hα h).mp ⟨p,hp,he⟩
  obtain ⟨q,_,hq,eq,_,_,hb⟩ := gaussianWidth_extrema hα hv
  have hm : IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} q :=
    isMinOn_iff.mpr fun r hr => (hb r hr.1 hr.2).1
  obtain ⟨σ,hσ⟩ := bound11_Q3_orbit hα hp hq (he.trans eq.symm) hP
    (bound11_low_label hs ha ht hh hl hq eq hm)
  have hw := (congrArg gaussianWidth hσ).trans (gaussianWidth_perm q σ)
  exact isMinOn_iff.mpr fun r h => hw.trans_le (isMinOn_iff.mp hm r h)

end Selection
