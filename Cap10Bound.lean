import Cap10Core

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem cap10_tail {p : ℝ → ℝ} {x a b L U g H : ℝ}
    (hp : Monotone p) (hc : Cap10Bend x p) (ha : ∃ u < a, 0 < p u)
    (hab : a < b) (hl : 0 < L) (h1 : L ≤ p a) (h2 : p b ≤ U)
    (hg : 0 < g) (h3 : g ≤ osc9Z x b - osc9Z x a) (h4 : -osc9Z x b ≤ H)
    (t : ℝ) : p t ≤ max U (exp (log U + (log U-log L)*H/g)) := by
  rcases le_or_gt t b with ht|ht
  · exact (hp ht).trans (h2.trans (le_max_left _ _))
  apply le_max_of_le_right
  have ha' := hl.trans_le h1
  have hb := ha'.trans_le (hp hab.le)
  have ht' := hb.trans_le (hp ht.le)
  rw [← log_le_log_iff ht' (exp_pos _),log_exp]
  have h := hc _ _ _ hab ht ha
  have h0 := Real.log_le_log hb h2
  have h5 : osc9Z x t ≤ 0 := Real.log_nonpos (gaussianPhi_pos _).le (gaussianPhi_le_one _)
  have h6 : (log (p t)-log (p b))*g ≤ (log U-log L)*H := by
    refine (mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr (Real.log_le_log hb (hp ht.le)))).trans
      (h.trans ?_)
    exact mul_le_mul (sub_le_sub h0 (Real.log_le_log hl h1)) (by linarith only [h4,h5])
      (sub_nonneg.mpr ((osc9_zmono x ht).le))
      (sub_nonneg.mpr (Real.log_le_log hl (h1.trans ((hp hab.le).trans h2))))
  linarith only [h0,(le_div_iff₀ hg).mpr h6]

theorem cap10_bdd {x : ℝ} {p : ℝ → ℝ} (hp : Monotone p) (hc : Cap10Bend x p) :
    BddAbove (range p) := by
  by_cases h : ∃ u, 0 < p u
  · obtain ⟨u,hu⟩ := h
    have ha := lt_add_one u
    have hb := lt_add_one (u+1)
    have ht := cap10_tail hp hc ⟨u,ha,hu⟩ hb (hu.trans_le (hp ha.le)) le_rfl le_rfl
      (sub_pos.mpr (osc9_zmono x hb)) le_rfl le_rfl
    exact ⟨_,by rintro _ ⟨t,rfl⟩;exact ht t⟩
  push_neg at h
  exact ⟨0,by rintro _ ⟨t,rfl⟩; exact h t⟩

theorem Cap10Law.bdd {x : ℝ} {p : ℝ → ℝ} (h : Cap10Law x p) : BddAbove (range p) :=
  cap10_bdd h.mono h.bend

end Selection
