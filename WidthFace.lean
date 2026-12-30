import WidthDual
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Passage from unrestricted offsets to a face of the probability simplex.
Lowering the scores outside the support preserves the price term, while
the realized maximum eventually equals the supported maximum at each sample. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology

namespace Selection

variable {n : ℕ} {p : Fin n → ℝ} {r : Fin n → Fin n}

/-- Charge only inactive labels a penalty of N. -/
def lowerOutside (p c : Fin n → ℝ) (N : ℕ) (i : Fin n) : ℝ :=
  if 0 < p i then c i else c i - N

theorem lowerOutside_sum (hp : Law p) (c : Fin n → ℝ) (N : ℕ) :
    ∑ i, p i * lowerOutside p c N i = ∑ i, p i * c i := by
  apply Finset.sum_congr rfl
  intro i _
  rcases (hp.1 i).eq_or_lt with hi | hi
  · simp [← hi]
  · simp [lowerOutside, hi]

variable [NeZero n]

theorem faceTop_le_penalized (hr : Active p r) (x c : Fin n → ℝ) (N : ℕ) :
    topValue (fun i => x (r i) + c (r i)) ≤
      topValue (fun i => x i + lowerOutside p c N i) := by
  apply topValue_le
  intro i
  simpa only [lowerOutside, if_pos (hr.1 i)] using
    le_topValue (fun j => x j + lowerOutside p c N j) (r i)

theorem penalized_le_full (p x c : Fin n → ℝ) (N : ℕ) :
    topValue (fun i => x i + lowerOutside p c N i) ≤ topValue (fun i => x i + c i) := by
  apply topValue_le
  intro i
  apply le_trans _ (le_topValue (fun j => x j + c j) i)
  apply add_le_add_left
  unfold lowerOutside
  split
  · exact le_rfl
  · exact sub_le_self _ (Nat.cast_nonneg _)

/-- A sample-dependent finite penalty suffices for exact equality. -/
theorem penalized_eventually_face (hr : Active p r) (x c : Fin n → ℝ) :
    ∀ᶠ N : ℕ in atTop, topValue (fun i => x i + lowerOutside p c N i) =
      topValue (fun i => x (r i) + c (r i)) := by
  obtain ⟨k, hk⟩ := exists_nat_ge
    (topValue (fun i => x i + c i) - topValue (fun i => x (r i) + c (r i)))
  refine (eventually_ge_atTop k).mono fun N hN => ?_
  refine le_antisymm (topValue_le fun i => ?_) (faceTop_le_penalized hr x c N)
  by_cases hi : 0 < p i
  · have h := le_topValue (fun j => x (r j) + c (r j)) i
    rw [hr.2 i hi] at h
    simpa only [lowerOutside, if_pos hi] using h
  · rw [lowerOutside, if_neg hi, ← add_sub_assoc]
    have hb : (k : ℝ) ≤ N := Nat.cast_le.mpr hN
    linarith [le_topValue (fun j => x j + c j) i]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Fin n → Ω → ℝ}

theorem penalized_surplus_tendsto (hZ : ∀ i, Integrable (Z i) μ) (hr : Active p r)
    (c : Fin n → ℝ) :
    Tendsto (fun N => surplus μ Z (lowerOutside p c N)) atTop (𝓝 (faceB μ Z r c)) := by
  let U := fun ω => topValue (fun i => Z i ω + c i)
  let L := fun ω => topValue (fun i => Z (r i) ω + c (r i))
  let F := fun N ω => topValue (fun i => Z i ω + lowerOutside p c N i)
  have hu : Integrable U μ := topIntegrable hZ c
  have hl : Integrable L μ := faceB_int hZ r c
  refine tendsto_integral_of_dominated_convergence (F := F) (f := L)
    (fun ω => |U ω| + |L ω|) (fun N => (topIntegrable hZ _).aestronglyMeasurable)
    (hu.abs.add hl.abs) ?_ ?_
  · refine fun N => Eventually.of_forall fun ω => ?_
    have hlo : L ω ≤ F N ω := faceTop_le_penalized hr (fun i => Z i ω) c N
    have hhi : F N ω ≤ U ω := penalized_le_full p (fun i => Z i ω) c N
    change ‖F N ω‖ ≤ |U ω| + |L ω|
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [abs_nonneg (L ω), abs_nonneg (U ω),
      (abs_le.mp (le_refl |L ω|)).1, le_abs_self (U ω)]
  · refine Eventually.of_forall fun ω => tendsto_const_nhds.congr' ?_
    exact (penalized_eventually_face hr (fun i => Z i ω) c).mono fun _ he => he.symm

/-- Unrestricted costs dominate the average of the unshifted means.
No centering assumption is needed for a finite lower bound. -/
theorem fullCost_bddBelow (hZ : ∀ i, Integrable (Z i) μ) (hp : Law p) :
    BddBelow (Set.range (cost μ Z id p)) := by
  refine ⟨∑ i, p i * (∫ ω, Z i ω ∂μ), ?_⟩
  rintro _ ⟨c, rfl⟩
  rw [cost_sum μ Z id hp]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp.1 i)
  rw [le_sub_iff_add_le]
  have hi := integral_mono ((hZ i).add (integrable_const (c i)))
    (topIntegrable hZ c) (fun ω => le_topValue (fun j => Z j ω + c j) i)
  simp only [Pi.add_apply] at hi
  rw [integral_add (hZ i) (integrable_const _)] at hi
  simpa [faceB, surplus] using hi

/-- Every face price gives an upper bound on the full dual infimum. -/
theorem width_le_faceCost (hZ : ∀ i, Integrable (Z i) μ) (hp : Law p)
    (hr : Active p r) (c : Fin n → ℝ) : width μ Z p ≤ cost μ Z r p c := by
  unfold cost
  rw [le_sub_iff_add_le]
  apply ge_of_tendsto' (penalized_surplus_tendsto hZ hr c)
  intro N
  have h : width μ Z p ≤ cost μ Z id p (lowerOutside p c N) :=
    csInf_le (fullCost_bddBelow hZ hp) (Set.mem_range_self _)
  rw [cost, lowerOutside_sum hp, le_sub_iff_add_le] at h
  exact h

/-- Restricting the maximum to the positive coordinates leaves the dual
infimum unchanged, even when the unrestricted infimum is not attained. -/
theorem width_eq_faceInf (hZ : ∀ i, Integrable (Z i) μ) (hp : Law p)
    (hr : Active p r) : width μ Z p = sInf (Set.range (cost μ Z r p)) := by
  have hl : ∀ y ∈ Set.range (cost μ Z r p), width μ Z p ≤ y := by
    rintro _ ⟨c, rfl⟩
    exact width_le_faceCost hZ hp hr c
  refine le_antisymm (le_csInf (Set.range_nonempty _) hl) ?_
  unfold width
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨c, rfl⟩
  refine le_trans (csInf_le ⟨width μ Z p, hl⟩ (Set.mem_range_self c)) ?_
  apply sub_le_sub_right
  refine integral_mono (faceB_int hZ r c) (topIntegrable hZ c) ?_
  intro ω
  exact topValue_le fun i => le_topValue (fun j => Z j ω + c j) (r i)

end Selection

