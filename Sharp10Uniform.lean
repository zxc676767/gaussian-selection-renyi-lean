import Sharp10Cubic
import Sharp10Floor
import Sharp10IntGrid

/-! A finite set of directed integer comparisons controls the margin
quadratically on the entire bounded interval. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x y z κ β α : ℝ}


theorem sharp10_asc_floor (f : ℕ → ℝ) (m : ℕ) (h : ∀ i : Fin m, Sharp10Edge (f i) (f (i.val+1)))
    (ht : f 0 ≤ x) (hl : x ≤ f m) : 9/10^16 ≤ sharp10F x ∨ m = 0 := by
  induction m with
  | zero => exact Or.inr rfl
  | succ n ih =>
    have h1 := sharp10_edge_floor (h ⟨n,Nat.lt_succ_self n⟩)
    left
    rcases le_or_gt (f n) x with hn|hn
    · exact h1 x ⟨hn,hl⟩
    rcases ih (fun i => h i.castSucc) hn.le with hs|rfl
    · exact hs
    exact (not_lt_of_ge ht hn).elim

theorem sharp10_desc_floor (f : ℕ → ℝ) (m : ℕ) (h : ∀ i : Fin m, Sharp10Edge (f (i.val+1)) (f i))
    (ht : x ≤ f 0) (hl : f m ≤ x) : 9/10^16 ≤ sharp10F x ∨ m = 0 := by
  induction m with
  | zero => exact Or.inr rfl
  | succ n ih =>
    have h1 := sharp10_edge_floor (h ⟨n,Nat.lt_succ_self n⟩)
    left
    rcases le_or_gt x (f n) with hn|hn
    · exact h1 x ⟨hl,hn⟩
    rcases ih (fun i => h i.castSucc) hn.le with hs|rfl
    · exact hs
    exact (not_lt_of_ge ht hn).elim

theorem sharp10_outer_floor (hg : Sharp10Grid) (ht : x ∈ Icc (-2.35:ℝ) (32/15))
    (h : 0.0003 < |x|) : 9/10^16 ≤ sharp10F x := by
  rcases lt_or_ge x 0 with hx|hx
  · rw [abs_of_neg hx] at h
    rcases le_or_gt x (-0.3) with hx'|hx'
    · have h0 : x ≤ sharp10Far 0 := by simpa [sharp10Far] using hx'
      have h1 : sharp10Far 90 ≤ x := by
        apply le_trans _ ht.1
        norm_num [sharp10Far]
      exact (sharp10_desc_floor _ _ hg.2.2 h0 h1).resolve_right (by decide)
    have h0 : x ≤ sharp10Left 0 := by
      norm_num [sharp10Left]
      linarith only [h]
    have h1 : sharp10Left 90 ≤ x := by
      apply le_trans _ hx'.le
      norm_num [sharp10Left]
    exact (sharp10_desc_floor _ _ hg.2.1 h0 h1).resolve_right (by decide)
  rw [abs_of_nonneg hx] at h
  have h0 : sharp10Right 0 ≤ x := by simpa [sharp10Right] using h.le
  have h1 : x ≤ sharp10Right 94 := by
    apply le_trans ht.2
    norm_num [sharp10Right]
  exact (sharp10_asc_floor _ _ hg.1 h0 h1).resolve_right (by decide)

theorem sharp10_grid_uniform (hg : Sharp10Grid) (ht : x ∈ Icc (-2.35:ℝ) (32/15)) :
    x^2/10^16 ≤ sharp10F x := by
  rcases le_or_gt |x| 0.0003 with hs|hs
  · rcases eq_or_ne x 0 with rfl|hne
    · rw [sharp10F_zero]
      norm_num
    apply le_trans _ (sharp10_taylor (by linarith only [hs]) hne).le
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [hs]) (sq_nonneg x)
  apply le_trans _ (sharp10_outer_floor hg ht hs)
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith only [ht.1,ht.2]

theorem sharp10_arithmetic_uniform (hc : Sharp10Arithmetic) (ht : x ∈ Icc (-2.35:ℝ) (32/15)) :
    x^2/10^16 ≤ sharp10F x :=
  sharp10_grid_uniform (sharp10_arithmetic_grid hc) ht

theorem sharp10_arithmetic_strict (hc : Sharp10Arithmetic) (ht : x ∈ Icc (-2.35:ℝ) (32/15))
    (hne : x ≠ 0) : 0 < sharp10F x :=
  lt_of_lt_of_le (by positivity) (sharp10_arithmetic_uniform hc ht)

end Selection
