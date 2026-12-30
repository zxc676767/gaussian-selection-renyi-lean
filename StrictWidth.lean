import WidthContinuity
import WidthFace
import FaceMinimum
import NoTies

/-! A common supporting price on the union of two supports forces equal laws. -/

noncomputable section
open MeasureTheory
namespace Selection

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Fin n → Ω → ℝ}
  {r : Fin n → Fin n} {s p q : Fin n → ℝ}

/-- Each price on a containing face bounds the width, even if the smaller
law does not charge every label of that face. -/
theorem width_le_containing_face (hZ : ∀ i, Integrable (Z i) μ)
    (hp : Law p) (hr : Active s r) (hs : ∀ i, 0 < p i → 0 < s i)
    (c : Fin n → ℝ) : width μ Z p ≤ cost μ Z r p c := by
  obtain ⟨t, ht⟩ := active_exists hp
  apply (width_le_faceCost hZ hp ht c).trans
  unfold cost
  apply sub_le_sub_right
  apply integral_mono (faceB_int hZ t c) (faceB_int hZ r c)
  intro ω
  apply topValue_le
  intro i
  have h := le_topValue (fun j => Z (r j) ω + c (r j)) (t i)
  rw [hr.2 (t i) (hs _ (ht.1 i))] at h
  exact h

theorem cost_mixture (μ : Measure Ω) (Z : Fin n → Ω → ℝ) (r : Fin n → Fin n)
    (hp : Law p) (hq : Law q) {a b : ℝ} (hs : Law (a • p + b • q)) (c : Fin n → ℝ) :
    cost μ Z r (a • p + b • q) c = a * cost μ Z r p c + b * cost μ Z r q c := by
  rw [cost_sum μ Z r hp, cost_sum μ Z r hq, cost_sum μ Z r hs]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, mul_assoc]

/-- A strict convex combination has a minimizing price on its own support.
If concavity were an equality, this price would minimize both endpoint
costs on that same support. -/
theorem width_strictConcaveOn_of_face_injective
    (hZ : ∀ i, Integrable (Z i) μ) (hz : Centered μ Z)
    (hm : ∀ i, Measurable (Z i)) (ht : TieFree μ Z)
    (hinj : ∀ {r : Fin n → Fin n}, (∀ i, Integrable (Z i) μ) →
      (∀ i, Measurable (Z i)) → TieFree μ Z → ∀ {s p q : Fin n → ℝ},
      Active s r → ∀ c, (∀ d, cost μ Z r p c ≤ cost μ Z r p d) →
      (∀ d, cost μ Z r q c ≤ cost μ Z r q d) → p = q) :
    StrictConcaveOn ℝ {p | Law p} (width μ Z) := by
  have hconv : Convex ℝ {p : Fin n → ℝ | Law p} := convex_stdSimplex ℝ (Fin n)
  refine ⟨hconv, ?_⟩
  intro p hp q hq hne a b ha hb hab
  let s := a • p + b • q
  have hs : Law s := hconv hp hq ha.le hb.le hab
  obtain ⟨r, hr⟩ := active_exists hs
  obtain ⟨c, hc⟩ := face_minimum hZ hz hs hr
  have hl : cost μ Z r s c ≤ width μ Z s := by
    rw [width_eq_faceInf hZ hs hr]
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨d, rfl⟩
    exact hc d
  have hp' : Law p := hp
  have hq' : Law q := hq
  have lp : ∀ d, width μ Z p ≤ cost μ Z r p d :=
    width_le_containing_face hZ hp' hr fun i hi =>
      add_pos_of_pos_of_nonneg (mul_pos ha hi) (mul_nonneg hb.le (hq'.1 i))
  have lq : ∀ d, width μ Z q ≤ cost μ Z r q d :=
    width_le_containing_face hZ hq' hr fun i hi =>
      add_pos_of_nonneg_of_pos (mul_nonneg ha.le (hp'.1 i)) (mul_pos hb hi)
  change a * width μ Z p + b * width μ Z q < width μ Z s
  by_contra! hf
  have he := (cost_mixture μ Z r hp' hq' hs c).symm.trans_le (hl.trans hf)
  apply hne
  refine hinj (r := r) hZ hm ht hr c ?_ ?_
  · intro d
    by_contra! hd
    exact (not_lt_of_ge he) (add_lt_add_of_lt_of_le
      (mul_lt_mul_of_pos_left ((lp d).trans_lt hd) ha)
      (mul_le_mul_of_nonneg_left (lq c) hb.le))
  · intro d
    by_contra! hd
    exact (not_lt_of_ge he) (add_lt_add_of_le_of_lt
      (mul_le_mul_of_nonneg_left (lp c) ha.le)
      (mul_lt_mul_of_pos_left ((lq d).trans_lt hd) hb))

end Selection
