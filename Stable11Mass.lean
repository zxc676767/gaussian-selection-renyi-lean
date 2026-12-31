import List11Growth

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {α h : ℝ} {p : Fin (n+1) → ℝ}

def stable11Part (α h : ℝ) := 1-exp ((1-α)*h/α)

theorem stable11_pos (ha : 1 < α) (hh : 0 < h) : 0 < stable11Part α h := by
  apply sub_pos.mpr
  rw [exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr ha) hh) (by linarith)

theorem stable11_mass (ha : 1 < α) (hp : p ∈ fullList (n+1) α h)
    (ht : TwoPattern p 1 n) (i : Fin (n+1)) :
    stable11Part α h * nearUniform (n+1) i ≤ p i := by
  obtain ⟨x,y,hxy⟩ := ht
  have ht := hxy.total.mp hp.1.1
  simp only [Nat.cast_one,one_mul] at ht
  have hm := Finset.card_pos.mp (show 0 < (massClass p x).card by rw [hxy.2.2.1]; decide)
  obtain ⟨j,hj⟩ := hm
  have hx : x ≤ exp ((1-α)*h/α) := by
    rw [← mem_massClass.mp hj]
    have ht : 0 < α := by linarith
    apply le_of_not_gt
    intro he
    have hs := Real.rpow_lt_rpow (exp_pos _).le he ht
    rw [← exp_mul,div_mul_cancel₀ _ ht.ne'] at hs
    exact hs.not_le ((Finset.single_le_sum (s := Finset.univ) (f := fun k => p k^α)
      (fun k _ => Real.rpow_nonneg (hp.1.1.1 k) _) (Finset.mem_univ j)).trans_eq
      ((entropy_fiber_eq_power hp.1.1 ha h).mp hp.1.2.1))
  have hy : y ≤ p i := by
    rcases hxy.2.2.2.2 i with he|he|he
    · exact hxy.2.1.le.trans_eq he.symm
    · exact he.ge
    exact ((hp.2 i).ne he.symm).elim
  refine le_trans ?_ hy
  rw [nearUniform,mul_one_div,div_le_iff₀ (by positivity : (0:ℝ) < ↑(n+1:ℕ))]
  unfold stable11Part
  push_cast
  linarith only [ht,hx,hxy.1]

theorem stable11_scale (ha : 1 < α) (hh : 0 < h) (hp : p ∈ fullList (n+1) α h)
    (ht : TwoPattern p 1 n) :
    stable11Part α h * gaussianWidth (nearUniform (n+1)) ≤ gaussianWidth p :=
  scale_width_le (canonical_scores (n+1)).1 (canonical_scores (n+1)).2.1
    (nearUniform_law (Nat.succ_pos _)) hp.1.1 (stable11_pos ha hh).le
    (stable11_mass ha hp ht)

end Selection
