import Run18StarBoundEnvelope

/-! Minimize the separated upper bound exactly. -/
noncomputable section
open Set Real MeasureTheory ProbabilityTheory
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ} {i j : Fin n}

theorem star18_exact (hp : Law p) (hj : 0 < p j) :
    ∃ c, (∫ x, star18Envelope p j c x ∂gaussianSpace n) - ∑ i, p i * c i =
      star18Cost p j := by
  have hex (i : Fin n) : ∃ t : ℝ, i ∈ star18Set p j →
      p i * t + (∫ x, max (x i - x j - t) 0 ∂gaussianSpace n) = √2 * bin18G (p i) := by
    by_cases hi : i ∈ star18Set p j
    · obtain ⟨hne,hb⟩ := star18_mem hp hj hi
      obtain ⟨t,ht⟩ := mix18_contact hb
      exact ⟨t,fun _ => by rw [mix18_two_int hne,ht]⟩
    exact ⟨0,fun h => (hi h).elim⟩
  choose t ht using hex
  let c := fun i => if i = j then (0:ℝ) else -t i
  refine ⟨c,?_⟩
  rw [star18_integral hp hj]
  apply Finset.sum_congr rfl
  intro i hi
  have he : c j - c i = t i := by simp [c,(star18_mem hp hj hi).1]
  unfold star18Gap
  rw [he]
  exact ht i hi

theorem star18_upper [NeZero n] (hp : Law p) (hj : 0 < p j) :
    gaussianWidth p ≤ star18Cost p j := by
  obtain ⟨c,hc⟩ := star18_exact hp hj
  rw [←hc]
  exact mix18_major hp c (star18_envelope_int p j c)
    (fun x _ hi => star18_dominates j c x hi)

theorem star18_minor (hp : Law p) (hj : 0 < p j) (c : Fin n → ℝ) :
    star18Cost p j ≤ (∫ x, star18Envelope p j c x ∂gaussianSpace n) - ∑ i, p i * c i := by
  rw [star18_integral hp hj]
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨hne,hb⟩ := star18_mem hp hj hi
  unfold star18Gap
  rw [mix18_two_int hne]
  exact mix18_minor hb _

end Selection
