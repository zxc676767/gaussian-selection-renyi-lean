import Run18BarrierWindow

/-! Failure occurs on a nonempty maximizing set. -/
noncomputable section
open Real Set
namespace Selection

theorem barrier18_exclude {n : ℕ} [NeZero n] {a z : ℝ}
    (hn : 2 < n) (ha : 1 < a) (hz : 0 ≤ z)
    (hc : a-1 ≤ barrier18Cut (barrier18K (n-1)) z) :
    (∃ p : Fin n → ℝ, Law p ∧ entropy a p = log 2 ∧
      IsMaxOn gaussianWidth {q | Law q ∧ entropy a q = log 2} p) ∧
    ∀ p : Fin n → ℝ, Law p → entropy a p = log 2 →
      IsMaxOn gaussianWidth {q | Law q ∧ entropy a q = log 2} p →
      ¬TwoPattern p 1 (n-1) := by
  have hh : log 2 ∈ Icc (0:ℝ) (log n) := ⟨log_nonneg (by norm_num),
    log_le_log (by norm_num) (by exact_mod_cast hn.le)⟩
  obtain ⟨_,p,_,_,hp,he,hw⟩ := gaussianWidth_extrema (n := n) ha hh
  refine ⟨⟨p,hp,he,isMaxOn_iff.mpr fun q hq => (hw q hq.1 hq.2).2⟩,?_⟩
  intro q hq heq hwq ht
  exact not_lt_of_ge hc (barrier18_necessary hn ha ⟨q,hq,heq,ht,hwq⟩ hz)

end Selection
