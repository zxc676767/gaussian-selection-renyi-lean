import SelectionDual
import RenyiLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Repeating one active coordinate at each inactive label preserves a
maximum over the support without using extended real offsets. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Selection

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {p q : Fin n → ℝ}

def Active (p : Fin n → ℝ) (r : Fin n → Fin n) : Prop :=
  (∀ i, 0 < p (r i)) ∧ ∀ i, 0 < p i → r i = i

theorem active_exists (hp : Law p) : ∃ r, Active p r := by
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (support_pos hp)
  refine ⟨fun i => if 0 < p i then i else k, ?_, fun i hi => if_pos hi⟩
  intro i
  dsimp only
  split
  · assumption
  · exact mem_positiveSupport.mp hk

variable [NeZero n] {μ : Measure Ω} {Z : Fin n → Ω → ℝ} {r : Fin n → Fin n}

def faceB (μ : Measure Ω) (Z : Fin n → Ω → ℝ) (r : Fin n → Fin n) (c : Fin n → ℝ) :=
  surplus μ (fun i => Z (r i)) (fun i => c (r i))

def cost (μ : Measure Ω) (Z : Fin n → Ω → ℝ) (r : Fin n → Fin n)
    (p c : Fin n → ℝ) : ℝ := faceB μ Z r c - ∑ i, p i * c i

def width (μ : Measure Ω) (Z : Fin n → Ω → ℝ) (p : Fin n → ℝ) : ℝ :=
  sInf (Set.range (cost μ Z id p))

def Centered (μ : Measure Ω) (Z : Fin n → Ω → ℝ) : Prop :=
  ∀ i, (∫ ω, Z i ω ∂μ) = 0

theorem cost_sum (μ : Measure Ω) (Z : Fin n → Ω → ℝ) (r : Fin n → Fin n)
    (hp : Law p) (c : Fin n → ℝ) :
    cost μ Z r p c = ∑ i, p i * (faceB μ Z r c - c i) := by
  simp only [cost, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, one_mul]

theorem topValue_sub (x : Fin n → ℝ) (a : ℝ) :
    topValue (fun i => x i - a) = topValue x - a := by
  apply le_antisymm (topValue_le (fun i => sub_le_sub_right (le_topValue x i) a))
  rw [sub_le_iff_le_add]
  exact topValue_le fun i => sub_le_iff_le_add.mp (le_topValue (fun i => x i - a) i)

theorem topValue_add_bound {x y : Fin n → ℝ} {b : ℝ} (h : ∀ i, x i - y i ≤ b) :
    topValue x ≤ topValue y + b := by
  apply topValue_le
  intro i
  linarith [h i, le_topValue y i]

variable [IsProbabilityMeasure μ]

theorem faceB_int (hZ : ∀ i, Integrable (Z i) μ) (r : Fin n → Fin n) (c : Fin n → ℝ) :
    Integrable (fun ω => topValue (fun i => Z (r i) ω + c (r i))) μ :=
  topIntegrable (Z := fun i => Z (r i)) (fun i => hZ (r i)) (fun i => c (r i))


theorem faceB_le (hZ : ∀ i, Integrable (Z i) μ) (r : Fin n → Fin n)
    (c d : Fin n → ℝ) : faceB μ Z r c ≤ faceB μ Z r d + ‖c - d‖ := by
  have h := integral_mono (faceB_int hZ r c)
    ((faceB_int hZ r d).add (integrable_const ‖c - d‖)) (by
      intro ω
      apply topValue_add_bound
      intro i
      rw [add_sub_add_left_eq_sub]
      exact (le_abs_self _).trans (norm_le_pi_norm (c - d) (r i)))
  simp only [Pi.add_apply] at h
  rw [integral_add (faceB_int hZ r d) (integrable_const _)] at h
  simpa [faceB, surplus] using h

theorem faceB_continuous (hZ : ∀ i, Integrable (Z i) μ) (r : Fin n → Fin n) :
    Continuous (faceB μ Z r) := by
  suffices LipschitzWith 1 (faceB μ Z r) from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro c d
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul, abs_le]
  have h := faceB_le hZ r d c
  rw [norm_sub_rev] at h
  constructor <;> linarith [faceB_le hZ r c d]

theorem cost_continuous (hZ : ∀ i, Integrable (Z i) μ) (r : Fin n → Fin n)
    (p : Fin n → ℝ) : Continuous (cost μ Z r p) := by
  unfold cost
  exact (faceB_continuous hZ r).sub (continuous_finset_sum _ fun i _ =>
    continuous_const.mul (continuous_apply i))

theorem offset_le_faceB (hZ : ∀ i, Integrable (Z i) μ) (hz : Centered μ Z)
    (r : Fin n → Fin n) (c : Fin n → ℝ) (i : Fin n) : c (r i) ≤ faceB μ Z r c := by
  have h := integral_mono ((hZ (r i)).add (integrable_const (c (r i))))
    (faceB_int hZ r c) (fun ω => le_topValue (fun j => Z (r j) ω + c (r j)) i)
  simp only [Pi.add_apply] at h
  rw [integral_add (hZ (r i)) (integrable_const _), hz (r i)] at h
  simpa [faceB, surplus] using h

theorem deficit_nonneg (hZ : ∀ i, Integrable (Z i) μ) (hz : Centered μ Z)
    (hp : Law p) (hr : Active p r) (c : Fin n → ℝ) (i : Fin n) :
    0 ≤ p i * (faceB μ Z r c - c i) := by
  rcases (hp.1 i).eq_or_lt with hi | hi
  · simp [← hi]
  have h := offset_le_faceB hZ hz r c i
  rw [hr.2 i hi] at h
  exact mul_nonneg hi.le (sub_nonneg.mpr h)

theorem cost_nonneg (hZ : ∀ i, Integrable (Z i) μ) (hz : Centered μ Z)
    (hp : Law p) (hr : Active p r) (c : Fin n → ℝ) : 0 ≤ cost μ Z r p c := by
  rw [cost_sum μ Z r hp]
  exact Finset.sum_nonneg fun i _ => deficit_nonneg hZ hz hp hr c i

