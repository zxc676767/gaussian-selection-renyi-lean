import WidthDual

/-! Continuity of the infimum across changes of support. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Selection

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Fin n → Ω → ℝ} {p q : Fin n → ℝ}

theorem full_cost_nonneg (hZ : ∀ i, Integrable (Z i) μ) (hz : Centered μ Z)
    (hp : Law p) (c : Fin n → ℝ) : 0 ≤ cost μ Z id p c := by
  rw [cost_sum μ Z id hp]
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (hp.1 i) (sub_nonneg.mpr (offset_le_faceB hZ hz id c i))

theorem width_le_cost (hZ : ∀ i, Integrable (Z i) μ) (hz : Centered μ Z)
    (hp : Law p) (c : Fin n → ℝ) : width μ Z p ≤ cost μ Z id p c := by
  apply csInf_le _ (Set.mem_range_self c)
  refine ⟨0, ?_⟩
  rintro _ ⟨d, rfl⟩
  exact full_cost_nonneg hZ hz hp d

theorem width_nonneg (hZ : ∀ i, Integrable (Z i) μ) (hz : Centered μ Z)
    (hp : Law p) : 0 ≤ width μ Z p := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨d, rfl⟩
  exact full_cost_nonneg hZ hz hp d

theorem scale_width_le (hZ : ∀ i, Integrable (Z i) μ) (hz : Centered μ Z)
    (hp : Law p) (hq : Law q) {d : ℝ} (hd : 0 ≤ d) (hle : ∀ i, d * p i ≤ q i) :
    d * width μ Z p ≤ width μ Z q := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨c, rfl⟩
  apply (mul_le_mul_of_nonneg_left (width_le_cost hZ hz hp c) hd).trans
  rw [cost_sum μ Z id hp, cost_sum μ Z id hq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hle i) (sub_nonneg.mpr (offset_le_faceB hZ hz id c i))

/-- Concavity includes line segments joining different faces of the simplex. -/
theorem width_concaveOn (hZ : ∀ i, Integrable (Z i) μ) (hz : Centered μ Z) :
    ConcaveOn ℝ {p | Law p} (width μ Z) := by
  have hconv : Convex ℝ {p : Fin n → ℝ | Law p} := convex_stdSimplex ℝ (Fin n)
  refine ⟨hconv, ?_⟩
  intro p hp q hq a b ha hb hab
  have hmix : Law (a • p + b • q) := hconv hp hq ha hb hab
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨c, rfl⟩
  apply (add_le_add (mul_le_mul_of_nonneg_left (width_le_cost hZ hz hp c) ha)
    (mul_le_mul_of_nonneg_left (width_le_cost hZ hz hq c) hb)).trans_eq
  rw [cost_sum μ Z id hp, cost_sum μ Z id hq, cost_sum μ Z id hmix]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, mul_assoc]

omit [NeZero n] in
/-- For each fixed shrinkage, the inequalities hold in one common relative
neighborhood. Coordinates vanishing at p only use nonnegativity of laws. -/
theorem eventually_scale_law (hp : Law p) {d : ℝ} (hd : d < 1) :
    ∀ᶠ q in 𝓝[{q | Law q}] p, ∀ i, d * p i ≤ q i := by
  apply eventually_all.mpr
  intro i
  rcases (hp.1 i).eq_or_lt with he | hi
  · have hev : ∀ᶠ q in 𝓝[{q | Law q}] p, Law q := self_mem_nhdsWithin
    exact hev.mono fun q hq => by rw [← he, mul_zero]; exact hq.1 i
  · have hdp : d * p i < p i := mul_lt_of_lt_one_left hi hd
    have hc : ContinuousWithinAt (fun q : Fin n → ℝ => q i) {q | Law q} p :=
      (continuous_apply i).continuousWithinAt
    exact ((tendsto_order.mp hc).1 _ hdp).mono fun _ h => h.le

theorem width_continuousOn (hZ : ∀ i, Integrable (Z i) μ) (hz : Centered μ Z) :
    ContinuousOn (width μ Z) {p | Law p} := by
  intro p hp
  have hev : ∀ᶠ q in 𝓝[{q | Law q}] p, Law q := self_mem_nhdsWithin
  apply tendsto_order.mpr
  constructor
  · intro a ha
    rcases lt_or_ge a 0 with ha0 | ha0
    · exact hev.mono fun _ hq => ha0.trans_le (width_nonneg hZ hz hq)
    have hw : 0 < width μ Z p := ha0.trans_lt ha
    obtain ⟨d, had, hd⟩ := exists_between (show a / width μ Z p < 1 by
      rw [div_lt_iff₀ hw, one_mul]; exact ha)
    have hd0 : 0 ≤ d := (div_nonneg ha0 hw.le).trans had.le
    exact (hev.and (eventually_scale_law hp hd)).mono fun _ hq =>
      ((div_lt_iff₀ hw).mp had).trans_le (scale_width_le hZ hz hp hq.1 hd0 hq.2)
  · intro b hb
    obtain ⟨_, ⟨c, rfl⟩, hc⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hb
    have hcont : Continuous (fun q => cost μ Z id q c) :=
      continuous_const.sub (continuous_finset_sum _ fun i _ =>
        (continuous_apply i).mul continuous_const)
    have hcont' : ContinuousWithinAt (fun q => cost μ Z id q c) {q | Law q} p :=
      hcont.continuousWithinAt
    exact (hev.and ((tendsto_order.mp hcont').2 b hc)).mono fun _ hq =>
      (width_le_cost hZ hz hq.1 c).trans_lt hq.2

/-- The minimum and maximum are attained for every admissible entropy level. -/
theorem width_extrema (hZ : ∀ i, Integrable (Z i) μ) (hz : Centered μ Z)
    {α h : ℝ} (ha : 1 < α) (hh : h ∈ Set.Icc 0 (Real.log n)) :
    ∃ p q : Fin n → ℝ, Law p ∧ entropy α p = h ∧ Law q ∧ entropy α q = h ∧
      ∀ r, Law r → entropy α r = h → width μ Z p ≤ width μ Z r ∧ width μ Z r ≤ width μ Z q :=
  entropy_fiber_extrema (NeZero.pos n) ha hh
    ((width_continuousOn hZ hz).mono (fun _ hx => hx.1))

end Selection
