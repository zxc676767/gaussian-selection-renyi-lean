import Mathlib.Probability.Independence.Basic

/-! Atomless independent scores have no ties at any fixed deterministic offset.
The exceptional null set may depend on that offset. -/

open MeasureTheory ProbabilityTheory

namespace Selection

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

def TieFree (μ : Measure Ω) (Z : Fin n → Ω → ℝ) : Prop :=
  ∀ c : Fin n → ℝ, ∀ᵐ ω ∂μ, Function.Injective (fun i => Z i ω + c i)

/-- Each vertical section of a translated diagonal contains at most one point. -/
theorem shiftedDiagonal_null (ν ρ : Measure ℝ) [SFinite ρ] [NoAtoms ρ] (a b : ℝ) :
    (ν.prod ρ) {z | z.1 + a = z.2 + b} = 0 := by
  have hs : MeasurableSet {z : ℝ × ℝ | z.1 + a = z.2 + b} :=
    (isClosed_eq (continuous_fst.add continuous_const)
      (continuous_snd.add continuous_const)).measurableSet
  apply (Measure.measure_prod_null hs).mpr
  refine Filter.Eventually.of_forall fun x => ?_
  apply Set.Subsingleton.measure_zero
  intro y hy z hz
  change x + a = y + b at hy
  change x + a = z + b at hz
  exact add_right_cancel (hy.symm.trans hz)

variable {μ : Measure Ω} [IsFiniteMeasure μ]

theorem shiftedPair_ne_ae {X Y : Ω → ℝ}
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    (hind : IndepFun X Y μ) (hρ : NoAtoms (μ.map Y)) (a b : ℝ) :
    ∀ᵐ ω ∂μ, X ω + a ≠ Y ω + b := by
  have hs : MeasurableSet {z : ℝ × ℝ | z.1 + a = z.2 + b} :=
    (isClosed_eq (continuous_fst.add continuous_const)
      (continuous_snd.add continuous_const)).measurableSet
  have h := shiftedDiagonal_null (μ.map X) (μ.map Y) a b
  rw [← (indepFun_iff_map_prod_eq_prod_map_map hX hY).mp hind,
    Measure.map_apply_of_aemeasurable (hX.prod_mk hY) hs] at h
  rw [ae_iff]
  simp only [ne_eq, not_not]
  exact h

/-- Pairwise independence suffices. Identical laws are unnecessary. -/
theorem tieFree_of_pairwise {Z : Fin n → Ω → ℝ}
    (hZ : ∀ i, AEMeasurable (Z i) μ) (hρ : ∀ i, NoAtoms (μ.map (Z i)))
    (hind : ∀ i j, i ≠ j → IndepFun (Z i) (Z j) μ) : TieFree μ Z := by
  intro c
  have h : ∀ᵐ ω ∂μ, ∀ i j, i ≠ j → Z i ω + c i ≠ Z j ω + c j := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ hne => (hne hij).elim
    · exact (shiftedPair_ne_ae (hZ i) (hZ j) (hind i j hij) (hρ j) (c i) (c j)).mono
        (fun _ hne _ => hne)
  exact h.mono fun _ hw i j he => Classical.byContradiction fun hne => hw i j hne he

theorem tieFree_of_independent {Z : Fin n → Ω → ℝ}
    (hZ : ∀ i, AEMeasurable (Z i) μ) (hρ : ∀ i, NoAtoms (μ.map (Z i)))
    (hind : iIndepFun (fun _ => inferInstance) Z μ) : TieFree μ Z :=
  tieFree_of_pairwise hZ hρ (fun _ _ hij => hind.indepFun hij)

end Selection

