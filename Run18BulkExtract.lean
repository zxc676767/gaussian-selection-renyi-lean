import Run18BulkShape
import Run18BulkSplit
import Run18BulkTail
import Run18GroupUniform

/-! Extraction from an actual law gives all the finite-parameter
hypotheses of the block comparison. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


variable {n : ℕ} [NeZero n] {u : Fin n → ℝ} {a R : ℝ}

theorem Bulk18Head.extract (hc : Bulk18Head u (exp (-R)))
    (hu : Law u) (hf : ∀ l, 0 < u l) (ha : 1 < a) (ht : a ≤ 2) :
    ∃ (b : ℝ) (p q : Fin n → ℝ), b ∈ Ioo (0:ℝ) 1 ∧ Law p ∧ Law q ∧
      Disjoint (positiveSupport p) (positiveSupport q) ∧ u = mix18P b p q ∧
      Group18Bound p R ∧ group18Tail a b q ≤ (1/(n:ℝ))^(a-1)/exp (-R) ∧
      ∃ i j, i ≠ j ∧ exp (-R) ≤ b*p i ∧ exp (-R) ≤ b*p j := by
  obtain ⟨k,hk,hl,i,j,hne,hi,hj⟩ := hc
  obtain ⟨b,p,q,hb,hp,hq,hd,he,hs,hr⟩ := bulk18_split hu hf (fun l => u k < u l)
    ⟨i,hi⟩ ⟨k,lt_irrefl _⟩
  have hm (l) (h : u k < u l) : exp (-R) ≤ b*p l := (hl l h).le.trans_eq (hs l h).1.symm
  have hx : exp (-R) ≤ b := (hm i hi).trans
    (mul_le_of_le_one_right hb.1.le (law_le_one hp i))
  refine ⟨b,p,q,hb,hp,hq,hd,he,?_,?_,i,j,hne,hm i hi,hm j hj⟩
  · intro l h
    have ht' : u k < u l := by
      by_contra h₀
      exact h.ne' (hr l h₀).2
    have hh := log_le_log (exp_pos _) ((hm l ht').trans
      (mul_le_of_le_one_left h.le hb.2.le))
    rw [log_exp] at hh
    linarith only [hh]
  apply bulk18_tail hq hb ha ht (by positivity) _ (exp_pos _) hx
  intro l
  by_cases h : u k < u l
  · rw [(hs l h).2,mul_zero]
    positivity
  rw [(hr l h).1,le_antisymm (le_of_not_gt h) (hk l)]
  exact bulk18_least hu hk

end Selection
