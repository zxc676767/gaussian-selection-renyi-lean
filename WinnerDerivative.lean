import Winner
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Coordinate derivatives of the expected maximum. The winning label
is locally constant at every point of strict victory. The difference
quotients have the uniform integrable bound one. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace Selection
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
  {μ : Measure Ω} {Z : Fin n → Ω → ℝ}
  {p x c : Fin n → ℝ} {r : Fin n → Fin n} {k : Fin n}

def bump (c : Fin n → ℝ) (i : Fin n) (t : ℝ) (j : Fin n) : ℝ :=
  c j + if j = i then t else 0

omit [NeZero n] in
@[simp] theorem bump_zero (c : Fin n → ℝ) (i : Fin n) : bump c i 0 = c := by
  ext j
  simp [bump]

omit [NeZero n] in
theorem bump_continuous (c : Fin n → ℝ) (i j : Fin n) :
    Continuous (fun t => bump c i t j) := by
  by_cases h : j = i
  · simp only [bump, if_pos h]
    exact continuous_const.add continuous_id
  simp only [bump, if_neg h]
  exact continuous_const

omit [NeZero n] in
theorem Wins.stable (h : Wins p x k) (i : Fin n) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Wins p (bump x i t) k := by
  have hs : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j, 0 < p j → j ≠ k →
      bump x i t j < bump x i t k := by
    apply eventually_all.mpr
    intro j
    by_cases hj : 0 < p j ∧ j ≠ k
    · have ho := isOpen_lt (bump_continuous x i j) (bump_continuous x i k)
      have hz : (0 : ℝ) ∈ {t | bump x i t j < bump x i t k} := by
        simpa [bump] using h.2 j hj.1 hj.2
      exact (ho.eventually_mem hz).mono fun _ ht _ _ => ht
    exact Eventually.of_forall fun _ hj' hn => (hj ⟨hj', hn⟩).elim
  exact hs.mono fun _ ht => ⟨h.1, ht⟩

theorem Wins.derivative (h : Wins p x k) (hr : Active p r) (i : Fin n) :
    HasDerivAt (fun t => topValue (fun j => bump x i t (r j)))
      (if k = i then (1 : ℝ) else 0) 0 := by
  have hd : HasDerivAt (fun t => bump x i t k) (if k = i then (1 : ℝ) else 0) 0 := by
    by_cases hk : k = i
    · simp only [bump, if_pos hk]
      exact (hasDerivAt_id' (0 : ℝ)).const_add _
    simp only [bump, if_neg hk]
    exact hasDerivAt_const _ _
  exact hd.congr_of_eventuallyEq ((h.stable i).mono fun t ht => ht.top hr)


theorem bump_lipschitz (x : Fin n → ℝ) (r : Fin n → Fin n) (i : Fin n) :
    LipschitzWith 1 (fun t => topValue (fun j => bump x i t (r j))) := by
  have hb (t s : ℝ) : topValue (fun j => bump x i t (r j)) ≤
      topValue (fun j => bump x i s (r j)) + |t - s| := by
    apply topValue_add_bound
    intro j
    by_cases h : r j = i
    · simp only [bump, if_pos h, add_sub_add_left_eq_sub]
      exact le_abs_self _
    simp [bump, h]
  apply LipschitzWith.of_dist_le_mul
  intro t s
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, abs_le]
  have h := hb s t
  rw [abs_sub_comm] at h
  constructor <;> linarith [hb t s]

def perturbed (Z : Fin n → Ω → ℝ) (r : Fin n → Fin n) (c : Fin n → ℝ)
    (i : Fin n) (t : ℝ) (ω : Ω) : ℝ :=
  topValue (fun j => bump (fun k => Z k ω + c k) i t (r j))

omit [MeasurableSpace Ω] in
theorem perturbed_eq (Z : Fin n → Ω → ℝ) (r : Fin n → Fin n) (c : Fin n → ℝ)
    (i : Fin n) (t : ℝ) (ω : Ω) :
    perturbed Z r c i t ω = topValue (fun j => Z (r j) ω + bump c i t (r j)) := by
  simp only [perturbed, bump, add_assoc]


variable [IsProbabilityMeasure μ]

theorem faceB_derivative (hZ : ∀ i, Integrable (Z i) μ) (hm : ∀ i, Measurable (Z i))
    (ht : TieFree μ Z) (hr : Active p r) (c : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t => faceB μ Z r (bump c i t)) (pickMass μ (rule p Z c) i) 0 := by
  let s := {ω | rule p Z c ω = i}
  have hs : MeasurableSet s := pickFiber (rule_measurable hm p c) i
  have hf (t : ℝ) : Integrable (perturbed Z r c i t) μ := by
    rw [show perturbed Z r c i t =
      (fun ω => topValue (fun j => Z (r j) ω + bump c i t (r j))) from
        funext (perturbed_eq Z r c i t)]
    exact faceB_int hZ r _
  have hd : ∀ᵐ ω ∂μ, HasDerivAt (fun t => perturbed Z r c i t ω)
      (s.indicator (1 : Ω → ℝ) ω) 0 := by
    filter_upwards [rule_wins ht hr c] with ω hw
    simpa only [Set.indicator, s, Set.mem_setOf_eq, Pi.one_apply, perturbed]
      using hw.derivative hr i
  have hl : ∀ᵐ ω ∂μ, LipschitzOnWith (Real.nnabs (1 : ℝ))
      (fun t => perturbed Z r c i t ω) (Metric.ball 0 1) := by
    filter_upwards with ω
    have h1 : Real.nnabs 1 = 1 := by ext; simp [Real.nnabs]
    simpa only [h1, perturbed] using
      (bump_lipschitz (fun k => Z k ω + c k) r i).lipschitzOnWith
        (s := Metric.ball 0 1)

  have h := (hasDerivAt_integral_of_dominated_loc_of_lip
    (F := perturbed Z r c i) (bound := fun _ => (1 : ℝ)) (F' := s.indicator 1)
    zero_lt_one (Eventually.of_forall fun t => (hf t).aestronglyMeasurable) (hf 0)
    ((measurable_const (a := (1 : ℝ))).indicator hs).aestronglyMeasurable
    hl (integrable_const _) hd).2
  rw [integral_indicator_one hs] at h
  simpa only [perturbed_eq, faceB, surplus, pickMass, s] using h


theorem cost_derivative (hZ : ∀ i, Integrable (Z i) μ) (hm : ∀ i, Measurable (Z i))
    (ht : TieFree μ Z) (hr : Active p r) (q c : Fin n → ℝ) (i : Fin n) :
    HasDerivAt (fun t => cost μ Z r q (bump c i t))
      (pickMass μ (rule p Z c) i - q i) 0 := by
  have hw (t : ℝ) : ∑ j, q j * bump c i t j = (∑ j, q j * c j) + q i * t := by
    simp [bump, mul_add, Finset.sum_add_distrib, mul_ite]
  have hd : HasDerivAt (fun t => (∑ j, q j * c j) + q i * t) (q i) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul (q i)).const_add (∑ j, q j * c j))
  simp only [cost, hw]
  exact (faceB_derivative hZ hm ht hr c i).sub hd

theorem minimizing_mass (hZ : ∀ i, Integrable (Z i) μ) (hm : ∀ i, Measurable (Z i))
    (ht : TieFree μ Z) (hr : Active p r) {q : Fin n → ℝ} (c : Fin n → ℝ)
    (hc : ∀ d, cost μ Z r q c ≤ cost μ Z r q d) :
    pickMass μ (rule p Z c) = q := by
  ext i
  have hm' : IsLocalMin (fun t => cost μ Z r q (bump c i t)) 0 := by
    apply Eventually.of_forall
    intro t
    simpa only [bump_zero] using hc (bump c i t)
  exact sub_eq_zero.mp (hm'.hasDerivAt_eq_zero (cost_derivative hZ hm ht hr q c i))


theorem face_injective (hZ : ∀ i, Integrable (Z i) μ) (hm : ∀ i, Measurable (Z i))
    (ht : TieFree μ Z) {s p q : Fin n → ℝ} (hr : Active s r) (c : Fin n → ℝ)
    (hp : ∀ d, cost μ Z r p c ≤ cost μ Z r p d)
    (hq : ∀ d, cost μ Z r q c ≤ cost μ Z r q d) : p = q :=
  (minimizing_mass hZ hm ht hr c hp).symm.trans (minimizing_mass hZ hm ht hr c hq)

end Selection
