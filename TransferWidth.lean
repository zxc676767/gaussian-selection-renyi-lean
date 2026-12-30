import Attainment
import EntropyFloor

/-! Fractional reassignment using the slack of the full dual bound.
The two witness events may overlap. -/
noncomputable section
open MeasureTheory Filter
namespace Selection
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Fin n → Ω → ℝ}
  {p : Fin n → ℝ} {I : Ω → Fin n} {i j k : Fin n}

theorem transfer_dot (p : Fin n → ℝ) (i j : Fin n) (t : ℝ) (c : Fin n → ℝ) :
    ∑ l, massTransfer p j i t l * c l = ∑ l, p l * c l + t * (c j - c i) := by
  simp [massTransfer, sub_mul, add_mul, ite_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  ring

variable [NeZero n]

theorem slack_event (hZ : ∀ l, Integrable (Z l) μ) (hm : Measurable I)
    (hI : pickMass μ I = p) (he : reward μ Z I = width μ Z p)
    {S : Set Ω} (hs : MeasurableSet S) {v : ℝ}
    (hw : ∀ ω ∈ S, I ω = i ∧ v ≤ Z j ω - Z i ω)
    (c : Fin n → ℝ) :
    (μ S).toReal * (v + c j - c i) ≤ cost μ Z id p c - width μ Z p := by
  let g := fun ω => topValue (fun l => Z l ω + c l)
  let f := fun ω => Z (I ω) ω + c (I ω)
  have hg : Integrable g μ := topIntegrable hZ c
  have hf : Integrable f μ := shiftedIntegrable hZ hm c
  have h := integral_mono ((integrable_const (v + c j - c i)).indicator hs)
    (hg.sub hf) (by
      intro ω
      by_cases hω : ω ∈ S
      · rw [Set.indicator_of_mem hω, Pi.sub_apply]
        obtain ⟨ha, hb⟩ := hw ω hω
        dsimp only [g, f]
        rw [ha]
        linarith [le_topValue (fun l => Z l ω + c l) j]
      rw [Set.indicator_of_not_mem hω, Pi.sub_apply]
      exact sub_nonneg.mpr (le_topValue (fun l => Z l ω + c l) (I ω)))
  simp only [Pi.sub_apply] at h
  rw [integral_indicator_const _ hs, integral_sub hg hf] at h
  have ht : (∫ ω, f ω ∂μ) = width μ Z p + ∑ l, p l * c l := by
    rw [← he, ← hI]
    exact shiftedPick hZ hm c
  rw [ht, ← sub_sub, sub_right_comm] at h
  exact h


omit [NeZero n] in
theorem half_slack {d s A v : ℝ} (hd : 0 ≤ d) (hs : 0 ≤ s) (ha : 2*s ≤ A)
    (h : A * v ≤ d) : 2 * (s * v) ≤ d := by
  rw [← mul_assoc]
  rcases le_total 0 v with hv | hv
  · exact (mul_le_mul_of_nonneg_right ha hv).trans h
  exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hv).trans hd

theorem transfer_width (hZ : ∀ l, Integrable (Z l) μ) (hm : Measurable I)
    (hI : pickMass μ I = p) (he : reward μ Z I = width μ Z p)
    {S T : Set Ω} (hs : MeasurableSet S) (ht : MeasurableSet T) {v w a b : ℝ}
    (hw : ∀ ω ∈ S, I ω = i ∧ v ≤ Z j ω - Z i ω)
    (hu : ∀ ω ∈ T, I ω = i ∧ w ≤ Z k ω - Z i ω)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (has : 2*a ≤ (μ S).toReal) (hbt : 2*b ≤ (μ T).toReal) :
    width μ Z p + a*v + b*w ≤ width μ Z (massTransfer (massTransfer p j i a) k i b) := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨c, rfl⟩
  have hd : 0 ≤ cost μ Z id p c - width μ Z p := by
    rw [← he, ← hI]
    exact sub_nonneg.mpr (selectionBound hZ hm c)
  have h₁ := half_slack hd ha has (slack_event hZ hm hI he hs hw c)
  have h₂ := half_slack hd hb hbt (slack_event hZ hm hI he ht hu c)
  unfold cost at *
  rw [transfer_dot, transfer_dot]
  linarith

end Selection
