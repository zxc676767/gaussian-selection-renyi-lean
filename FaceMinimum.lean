import WidthDual

/-! A compact sublevel reduction valid on every support. Normalize the
expected maximum to zero, then bound each offset by the total loss. -/
noncomputable section
open MeasureTheory
namespace Selection
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Fin n → Ω → ℝ}
  {p : Fin n → ℝ} {r : Fin n → Fin n}

theorem faceB_translate (hZ : ∀ i, Integrable (Z i) μ)
    {c d : Fin n → ℝ} {a : ℝ} (hd : ∀ i, d (r i) = c (r i) - a) :
    faceB μ Z r d = faceB μ Z r c - a := by
  unfold faceB surplus
  simp only [hd, ← add_sub_assoc, topValue_sub]
  rw [integral_sub (faceB_int hZ r c) (integrable_const a)]
  simp

theorem compact_reduction (hZ : ∀ i, Integrable (Z i) μ) (hz : Centered μ Z)
    (hp : Law p) (hr : Active p r) (c : Fin n → ℝ)
    (hc : cost μ Z r p c ≤ cost μ Z r p 0) :
    ∃ d ∈ Set.Icc (fun i => -cost μ Z r p 0 / p i) (0 : Fin n → ℝ),
      cost μ Z r p d = cost μ Z r p c := by
  let d := fun i => if 0 < p i then c i - faceB μ Z r c else 0
  have hd : ∀ i, d (r i) = c (r i) - faceB μ Z r c := fun i => if_pos (hr.1 i)
  have hb : faceB μ Z r d = 0 := (faceB_translate hZ hd).trans (sub_self _)
  refine ⟨d, ⟨?_, ?_⟩, ?_⟩
  · intro i
    rcases (hp.1 i).eq_or_lt with hi | hi
    · simp [d, ← hi]
    have ht : p i * (faceB μ Z r c - c i) ≤ cost μ Z r p c := by
      rw [cost_sum μ Z r hp]
      exact Finset.single_le_sum (f := fun j => p j * (faceB μ Z r c - c j))
        (fun j _ => deficit_nonneg hZ hz hp hr c j) (Finset.mem_univ i)
    rw [div_le_iff₀ hi, show d i = c i - faceB μ Z r c from if_pos hi]
    linarith
  · intro i
    rcases (hp.1 i).eq_or_lt with hi | hi
    · simp [d, ← hi]
    have h := offset_le_faceB hZ hz r c i
    rw [hr.2 i hi] at h
    simpa [d, hi] using h
  · rw [cost_sum μ Z r hp, cost_sum μ Z r hp, hb]
    apply Finset.sum_congr rfl
    intro i _
    rcases (hp.1 i).eq_or_lt with hi | hi
    · simp [← hi]
    simp [d, hi]


theorem face_minimum (hZ : ∀ i, Integrable (Z i) μ) (hz : Centered μ Z)
    (hp : Law p) (hr : Active p r) :
    ∃ c, ∀ d, cost μ Z r p c ≤ cost μ Z r p d := by
  let S := Set.Icc (fun i => -cost μ Z r p 0 / p i) (0 : Fin n → ℝ)
  have h0 : (0 : Fin n → ℝ) ∈ S :=
    ⟨fun i => div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (cost_nonneg hZ hz hp hr 0))
      (hp.1 i), le_rfl⟩
  obtain ⟨c, _, hc⟩ := (show IsCompact S from isCompact_Icc).exists_isMinOn
    ⟨0, h0⟩ (cost_continuous hZ r p).continuousOn
  refine ⟨c, fun d => ?_⟩
  rcases le_total (cost μ Z r p 0) (cost μ Z r p d) with hd | hd
  · exact (hc h0).trans hd
  obtain ⟨e, he, heq⟩ := compact_reduction hZ hz hp hr d hd
  exact (hc he).trans_eq heq

end Selection
