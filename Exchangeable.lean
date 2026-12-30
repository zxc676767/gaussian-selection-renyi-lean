import WidthDual
import WinnerDerivative
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Pi

/-! Exchangeability, symmetry of the dual infimum and the ordering of offsets.
Independence enters only in deriving exchangeability from the marginal laws. -/

noncomputable section
open MeasureTheory ProbabilityTheory

namespace Selection

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ} {Z : Fin n → Ω → ℝ}

def ExchangeableScores (μ : Measure Ω) (Z : Fin n → Ω → ℝ) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), μ.map (fun ω i => Z (σ i) ω) = μ.map (fun ω i => Z i ω)

/-- The permuted vector has the product of the permuted marginal laws. -/
theorem permuted_jointLaw (hZ : ∀ i, Measurable (Z i))
    (hind : iIndepFun (fun _ => inferInstance) Z μ) (σ : Equiv.Perm (Fin n)) :
    μ.map (fun ω i => Z (σ i) ω) = Measure.pi (fun i => μ.map (Z (σ i))) := by
  letI := hind.isProbabilityMeasure
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply (measurable_pi_iff.mpr (fun i => hZ (σ i)))
    (MeasurableSet.pi (Set.to_countable _) (fun i _ => hs i))]
  have he : (fun ω i => Z (σ i) ω) ⁻¹' Set.pi Set.univ s =
      ⋂ i, Z i ⁻¹' s (σ.symm i) := by
    ext ω
    rw [Set.mem_preimage, Set.mem_univ_pi, Set.mem_iInter]
    constructor
    · intro h i
      simpa only [Equiv.apply_symm_apply, Set.mem_preimage] using h (σ.symm i)
    · intro h i
      have hi := h (σ i)
      rw [Equiv.symm_apply_apply] at hi
      exact hi
  rw [he, hind.meas_iInter (fun i => ⟨s (σ.symm i), hs _, rfl⟩),
    ← Equiv.prod_comp σ (fun i => μ (Z i ⁻¹' s (σ.symm i)))]
  apply Finset.prod_congr rfl
  intro i _
  rw [Equiv.symm_apply_apply, Measure.map_apply (hZ _) (hs _)]

theorem exchangeable_of_iid (hZ : ∀ i, Measurable (Z i))
    (hind : iIndepFun (fun _ => inferInstance) Z μ)
    (hsame : ∀ i j, μ.map (Z i) = μ.map (Z j)) : ExchangeableScores μ Z := by
  intro σ
  have h := permuted_jointLaw hZ hind (Equiv.refl _)
  rw [permuted_jointLaw hZ hind σ, funext (fun i => hsame (σ i) i)]
  exact h.symm

variable [NeZero n]

theorem topValue_perm (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    topValue (x ∘ σ) = topValue x := by
  refine le_antisymm (topValue_le fun i => le_topValue x (σ i)) (topValue_le fun i => ?_)
  simpa using le_topValue (x ∘ σ) (σ.symm i)

theorem measurable_offsetTop (c : Fin n → ℝ) :
    Measurable (fun x : Fin n → ℝ => topValue (fun i => x i + c i)) := by
  let F : Fin n → (Fin n → ℝ) → ℝ := fun i x => x i + c i
  have h : Measurable (Finset.univ.sup' Finset.univ_nonempty F) :=
    Finset.measurable_sup' Finset.univ_nonempty (f := F)
      (fun i _ => (measurable_pi_apply i).add measurable_const)
  have he : Finset.univ.sup' Finset.univ_nonempty F =
      (fun x : Fin n → ℝ => topValue (fun i => x i + c i)) :=
    funext fun x => Finset.sup'_apply Finset.univ_nonempty F x
  exact he ▸ h

theorem surplus_perm (hZ : ∀ i, Measurable (Z i)) (he : ExchangeableScores μ Z)
    (σ : Equiv.Perm (Fin n)) (c : Fin n → ℝ) :
    surplus μ Z (c ∘ σ) = surplus μ Z c := by
  let F := fun x : Fin n → ℝ => topValue (fun i => x i + c (σ i))
  have hF : Measurable F := measurable_offsetTop (c ∘ σ)
  have hX : Measurable (fun ω i => Z i ω) := measurable_pi_iff.mpr hZ
  have hY : Measurable (fun ω i => Z (σ i) ω) := measurable_pi_iff.mpr (fun i => hZ (σ i))
  change (∫ ω, F (fun i => Z i ω) ∂μ) = _
  rw [← integral_map hX.aemeasurable hF.aestronglyMeasurable, ← he σ,
    integral_map hY.aemeasurable hF.aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω =>
    topValue_perm σ (fun i => Z i ω + c i))

theorem fullCost_perm (hZ : ∀ i, Measurable (Z i)) (he : ExchangeableScores μ Z)
    (σ : Equiv.Perm (Fin n)) (p c : Fin n → ℝ) :
    cost μ Z id (p ∘ σ) (c ∘ σ) = cost μ Z id p c := by
  change surplus μ Z (c ∘ σ) - ∑ i, p (σ i) * c (σ i) =
    surplus μ Z c - ∑ i, p i * c i
  rw [surplus_perm hZ he σ c, Equiv.sum_comp σ (fun i => p i * c i)]

theorem width_perm (hZ : ∀ i, Measurable (Z i)) (he : ExchangeableScores μ Z)
    (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ) :
    width μ Z (p ∘ σ) = width μ Z p := by
  unfold width
  congr 1
  apply Set.Subset.antisymm
  · rintro _ ⟨c, rfl⟩
    refine ⟨c ∘ σ.symm, ?_⟩
    simpa [Function.comp_def] using fullCost_perm hZ he σ.symm (p ∘ σ) c
  · rintro _ ⟨c, rfl⟩
    exact ⟨c ∘ σ, fullCost_perm hZ he σ p c⟩

theorem surplus_perm_of_iid (hZ : ∀ i, Measurable (Z i))
    (hind : iIndepFun (fun _ => inferInstance) Z μ)
    (hsame : ∀ i j, μ.map (Z i) = μ.map (Z j)) (σ : Equiv.Perm (Fin n)) (c : Fin n → ℝ) :
    surplus μ Z (c ∘ σ) = surplus μ Z c :=
  surplus_perm hZ (exchangeable_of_iid hZ hind hsame) σ c

theorem width_perm_of_iid (hZ : ∀ i, Measurable (Z i))
    (hind : iIndepFun (fun _ => inferInstance) Z μ)
    (hsame : ∀ i j, μ.map (Z i) = μ.map (Z j)) (σ : Equiv.Perm (Fin n)) (p : Fin n → ℝ) :
    width μ Z (p ∘ σ) = width μ Z p :=
  width_perm hZ (exchangeable_of_iid hZ hind hsame) σ p

omit [NeZero n] in
/-- Exact change in the linear price term under a transposition. -/
theorem price_swap (p c : Fin n → ℝ) (i j : Fin n) :
    (∑ k, p k * c k) - (∑ k, p k * c (Equiv.swap i j k)) =
      (p i - p j) * (c i - c j) := by
  by_cases hij : i = j
  · simp [hij]
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ k, ((if k = i then p i * (c i - c j) else 0) +
              (if k = j then p j * (c j - c i) else 0)) := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hi : k = i
        · subst k
          simp [hij, mul_sub]
        by_cases hj : k = j
        · subst k
          simp [hi, mul_sub]
        simp [hi, hj, Equiv.swap_apply_of_ne_of_ne hi hj]
    _ = _ := by
        simp [Finset.sum_add_distrib]
        ring

/-- At a full dual minimum, sorting the prices cannot improve the objective. -/
theorem minimizing_offsets_ordered (hZ : ∀ i, Measurable (Z i))
    (he : ExchangeableScores μ Z) {p c : Fin n → ℝ}
    (hc : ∀ d, cost μ Z id p c ≤ cost μ Z id p d) (i j : Fin n) :
    0 ≤ (p i - p j) * (c i - c j) := by
  rw [← price_swap p c i j, sub_nonneg]
  have h := hc (c ∘ Equiv.swap i j)
  change surplus μ Z c - ∑ k, p k * c k ≤
    surplus μ Z (c ∘ Equiv.swap i j) - ∑ k, p k * c (Equiv.swap i j k) at h
  rw [surplus_perm hZ he] at h
  exact (sub_le_sub_iff_left _).mp h

theorem minimizing_offset_le (hZ : ∀ i, Measurable (Z i))
    (he : ExchangeableScores μ Z) {p c : Fin n → ℝ}
    (hc : ∀ d, cost μ Z id p c ≤ cost μ Z id p d)
    {i j : Fin n} (hij : p i < p j) : c i ≤ c j := by
  by_contra! h
  exact (not_lt.mpr (minimizing_offsets_ordered hZ he hc i j))
    (mul_neg_of_neg_of_pos (sub_neg.mpr hij) (sub_pos.mpr h))

/-- Permuting both target and offsets carries global minima to global minima. -/
theorem minimizing_perm (hZ : ∀ i, Measurable (Z i))
    (he : ExchangeableScores μ Z) {p c : Fin n → ℝ}
    (hc : ∀ d, cost μ Z id p c ≤ cost μ Z id p d) (σ : Equiv.Perm (Fin n)) (d : Fin n → ℝ) :
    cost μ Z id (p ∘ σ) (c ∘ σ) ≤ cost μ Z id (p ∘ σ) d := by
  rw [fullCost_perm hZ he σ]
  have h := fullCost_perm hZ he σ p (d ∘ σ.symm)
  have hd : (d ∘ σ.symm) ∘ σ = d := by ext i; simp
  rw [hd] at h
  rw [h]
  exact hc _

/-- With almost surely distinct shifted scores, distinct target masses
force strict ordering. If two offsets coincided, swapping their target
masses would preserve the same minimum, contradicting the derivative formula. -/
theorem minimizing_offset_lt [IsProbabilityMeasure μ] (hZ : ∀ i, Integrable (Z i) μ)
    (hm : ∀ i, Measurable (Z i)) (he : ExchangeableScores μ Z) (ht : TieFree μ Z)
    {p c : Fin n → ℝ} (hc : ∀ d, cost μ Z id p c ≤ cost μ Z id p d)
    {i j : Fin n} (hij : p i < p j) : c i < c j := by
  refine lt_of_le_of_ne (minimizing_offset_le hm he hc hij) ?_
  intro heq
  have hs : c ∘ Equiv.swap i j = c := by
    ext k
    by_cases hi : k = i
    · simp [hi, heq]
    by_cases hj : k = j
    · simp [hj, heq]
    simp [Equiv.swap_apply_of_ne_of_ne hi hj]
  have hswap := minimizing_perm hm he hc (Equiv.swap i j)
  rw [hs] at hswap
  have hr : Active (fun _ : Fin n => 1) id := ⟨fun _ => zero_lt_one, fun _ _ => rfl⟩
  have h := face_injective hZ hm ht hr c hc hswap
  exact hij.ne (by simpa using congrFun h i)

end Selection

