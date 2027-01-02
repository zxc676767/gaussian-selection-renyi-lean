import Run18RecoverTailUnique

/-! Inverse coordinates on a slice with prescribed leading label zero. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {q : Fin n → ℝ} {a h x y w m : ℝ}

variable {p : Fin (n+1) → ℝ}

def recovertail18Q (p : Fin (n+1) → ℝ) (k : Fin n) := p k.succ/(1-p 0)

theorem recovertail18_half (hp : Law p) (ha : 1 < a) (he : entropy a p = h)
    (hh : h ∈ Ioo 0 (log 2)) (hj : ∀ i, p i ≤ p 0) :
    1-p 0 ∈ Ioo (0:ℝ) (1/2) := by
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (support_pos hp)
  have h0 := (mem_positiveSupport.mp hi).trans_le (hj i)
  obtain ⟨hl,hu⟩ := bandtest18_max hp ha he h0 hj
  have hm := exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (sub_neg.mpr ha) hh.1) (zero_lt_one.trans ha))
  have ht := exp_lt_exp.mpr (neg_lt_neg hh.2)
  rw [exp_neg (log 2),exp_log (by norm_num : (0:ℝ) < 2)] at ht
  exact ⟨sub_pos.mpr (hu.trans_lt hm),by linarith only [ht,hl]⟩

theorem recovertail18_conditional (hp : Law p) (hx : 0 < 1-p 0) :
    Law (recovertail18Q p) := by
  refine ⟨fun i => div_nonneg (hp.1 _) hx.le,?_⟩
  have hs := hp.2
  rw [Fin.sum_univ_succ] at hs
  unfold recovertail18Q
  rw [← Finset.sum_div,show (∑ i : Fin n, p i.succ) = 1-p 0 by linarith only [hs],
    div_self hx.ne']

theorem recovertail18_decode (hx : 0 < 1-p 0) :
    recovertail18P (recovertail18Q p) (1-p 0) = p := by
  funext i
  cases i using Fin.cases with
  | zero => rw [recovertail18_zero,sub_sub_cancel]
  | succ k => rw [recovertail18_succ,recovertail18Q,mul_div_cancel₀ _ hx.ne']

theorem recovertail18_encode (q : Fin n → ℝ) (hx : 0 < x) :
    recovertail18Q (recovertail18P q x) = q := by
  funext k
  rw [recovertail18Q,recovertail18_zero,recovertail18_succ,sub_sub_cancel,
    mul_div_cancel_left₀ _ hx.ne']

end Selection
