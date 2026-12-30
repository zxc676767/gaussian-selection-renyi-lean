import Sharp10Radius
import Sharp10Uniform

/-! Once the origin has the certified radius 0.005, only 65 right,
54 left and 90 far cells remain. The 209 comparisons use 212 sample
values beyond the four already checked. -/
noncomputable section
open Real MeasureTheory Set Filter
open scoped Topology
namespace Selection
variable {n k : ℕ} {p v : Fin n → ℝ} {x y z κ β α : ℝ}


open SharpGap

def Sharp10Reduced : Prop :=
  (∀ i : Fin 65, Sharp10Check (sharp10Ri (i.val+29)) (sharp10Ri (i.val+30))) ∧
  (∀ i : Fin 54, Sharp10Check (sharp10Li (i.val+37)) (sharp10Li (i.val+36))) ∧
  (∀ i : Fin 90, Sharp10Check (sharp10Ti (i.val+1)) (sharp10Ti i))

theorem sharp10_reduced_floor (hc : Sharp10Reduced) (ht : x ∈ Icc (-2.35:ℝ) (32/15))
    (h : 0.005 < |x|) : 9/10^16 ≤ sharp10F x := by
  rcases lt_or_ge x 0 with hx|hx
  · rw [abs_of_neg hx] at h
    rcases le_or_gt x (-0.3) with hx'|hx'
    · have h0 : x ≤ sharp10Far 0 := by simpa [sharp10Far] using hx'
      have h1 : sharp10Far 90 ≤ x := by
        apply le_trans _ ht.1
        norm_num [sharp10Far]
      have he (i : Fin 90) := sharp10_check (sharp10_Ti _) (sharp10_Ti _) (hc.2.2 i)
      exact (sharp10_desc_floor sharp10Far 90 he h0 h1).resolve_right (by decide)
    have h0 : x ≤ sharp10Left 36 := by
      apply le_trans (show x ≤ -0.005 by linarith only [h])
      norm_num [sharp10Left]
    have h1 : sharp10Left (54+36) ≤ x := by
      apply le_trans _ hx'.le
      norm_num [sharp10Left]
    have he (i : Fin 54) := sharp10_check (sharp10_Li _) (sharp10_Li _) (hc.2.1 i)
    exact (sharp10_desc_floor (fun i => sharp10Left (i+36)) 54 he h0 h1).resolve_right (by decide)
  rw [abs_of_nonneg hx] at h
  have h0 : sharp10Right 29 ≤ x := by
    apply le_trans _ h.le
    norm_num [sharp10Right]
  have h1 : x ≤ sharp10Right (65+29) := by
    apply le_trans ht.2
    norm_num [sharp10Right]
  have he (i : Fin 65) := sharp10_check (sharp10_Ri _) (sharp10_Ri _) (hc.1 i)
  exact (sharp10_asc_floor (fun i => sharp10Right (i+29)) 65 he h0 h1).resolve_right (by decide)

theorem sharp10_reduced_uniform (hc : Sharp10Reduced) (ht : x ∈ Icc (-2.35:ℝ) (32/15)) :
    x^2/10^16 ≤ sharp10F x := by
  rcases le_or_gt |x| 0.005 with hs|hs
  · apply le_trans _ (sharp10_radius hs)
    exact div_le_div_of_nonneg_left (sq_nonneg x) (by norm_num) (by norm_num)
  apply le_trans _ (sharp10_reduced_floor hc ht hs)
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith only [ht.1,ht.2]

theorem sharp10_reduced_strict (hc : Sharp10Reduced) (ht : x ∈ Icc (-2.35:ℝ) (32/15))
    (hne : x ≠ 0) : 0 < sharp10F x :=
  lt_of_lt_of_le (by positivity) (sharp10_reduced_uniform hc ht)

theorem sharp10_reduced_center (hc : Sharp10Reduced) : Sharp9Center :=
  fun t ht => le_trans (by positivity : 0 ≤ t^2/10^16)
    (sharp10_reduced_uniform hc (Ioo_subset_Icc_self ht))

theorem sharp10_reduced_rank (hc : Sharp10Reduced) : RankThree triadOrder :=
  sharp9_center_rank (sharp10_reduced_center hc)

theorem sharp10_reduced_iff (hc : Sharp10Reduced) (ha : 1 < α) :
    RankThree α ↔ triadOrder ≤ α :=
  sharp9_center_iff (sharp10_reduced_center hc) ha

variable {h : ℝ} [NeZero n]

theorem sharp10_reduced_min_P (ha0 : triadOrder ≤ α) (hc : Sharp10Reduced)
    (hg : n ≤ 3 ∨ RankGrid) (hh : h ∈ Icc 0 (log n)) :
    ∃ P : Fin n → ℝ, Law P ∧ entropy α P = h ∧ Antitone P ∧
      (positiveSupport P).card = ⌈exp h⌉₊ ∧
      (TwoPattern P ⌈exp h⌉₊ 0 ∨ TwoPattern P (⌈exp h⌉₊-1) 1) ∧
      IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} P ∧
      ∀ q : Fin n → ℝ,
        (Law q ∧ entropy α q = h ∧ IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} q) ↔
          ∃ σ : Equiv.Perm (Fin n), q = P ∘ σ :=
  sharp9_center_min_P ha0 (sharp10_reduced_center hc) hg hh

theorem sharp10_reduced_max_Q (ha0 : triadOrder ≤ α) (hc : Sharp10Reduced) (hg : n ≤ 3 ∨ RankGrid)
    (hh : 0 < h) (hu : h < log n) :
    ∃ Q ∈ fullList n α h, TwoPattern Q 1 (n-1) ∧
      ∀ p : Fin n → ℝ,
        (Law p ∧ entropy α p = h ∧ IsMaxOn gaussianWidth {r | Law r ∧ entropy α r = h} p) ↔
          ∃ σ : Equiv.Perm (Fin n), p = Q ∘ σ :=
  sharp9_center_max_Q ha0 (sharp10_reduced_center hc) hg hh hu

end Selection
