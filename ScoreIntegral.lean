import Canonical
import Winner
import Mathlib.MeasureTheory.Integral.Prod

/-! An independent copy of the winning coordinate realizes the same joint
law. Conditioning on that copy reduces a winning probability to a scalar
integral, including on a proper face. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Selection
variable {n : ℕ} {p : Fin n → ℝ}

def gaussianPhi (x : ℝ) : ℝ := (gaussianReal 0 1 (Iio x)).toReal

def refreshCoordinate (i : Fin n) (z : ℝ × (Fin n → ℝ)) (j : Fin n) : ℝ :=
  if j = i then z.1 else z.2 j

theorem refresh_measurable (i : Fin n) : Measurable (refreshCoordinate i) := by
  apply measurable_pi_iff.mpr
  intro j
  by_cases he : j = i
  · simp only [refreshCoordinate, if_pos he]
    exact measurable_fst
  simp only [refreshCoordinate, if_neg he]
  exact (measurable_pi_apply j).comp measurable_snd

theorem refresh_map (i : Fin n) :
    ((gaussianReal 0 1).prod (gaussianSpace n)).map (refreshCoordinate i) =
      gaussianSpace n := by
  symm
  apply Measure.pi_eq
  intro s hs
  have he : refreshCoordinate i ⁻¹' (Set.pi Set.univ s) =
      (s i) ×ˢ (⋂ j ∈ Finset.univ.erase i, (fun x : Fin n → ℝ => x j) ⁻¹' s j) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, Set.mem_iInter,
      Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro hz
      exact ⟨by simpa [refreshCoordinate] using hz i,
        fun j hj => by simpa [refreshCoordinate, hj] using hz j⟩
    rintro ⟨hi, h⟩ j
    by_cases hj : j = i
    · subst j
      simpa [refreshCoordinate] using hi
    simpa only [refreshCoordinate, if_neg hj] using h j hj
  rw [Measure.map_apply (refresh_measurable i) (MeasurableSet.pi Set.countable_univ
    (fun i _ => hs i)), he, Measure.prod_prod, canonical_rectangle]
  exact Finset.mul_prod_erase _ (fun j => gaussianReal 0 1 (s j)) (Finset.mem_univ i)


theorem refreshed_winning_slice {i : Fin n} (hi : 0 < p i) (c : Fin n → ℝ) (t : ℝ) :
    Prod.mk t ⁻¹' (refreshCoordinate i ⁻¹'
      {x | Wins p (fun j => x j + c j) i}) =
    (⋂ j ∈ (positiveSupport p).erase i,
      (fun x : Fin n → ℝ => x j) ⁻¹' Iio (t + c i - c j)) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_iInter, Set.mem_Iio,
    Finset.mem_erase, mem_positiveSupport]
  constructor
  · intro h j hj
    have ht := h.2 j hj.2 hj.1
    exact lt_sub_iff_add_lt.mpr (by simpa [refreshCoordinate, hj.1] using ht)
  · intro h
    refine ⟨hi, ?_⟩
    intro j hj hne
    simpa [refreshCoordinate, hne] using lt_sub_iff_add_lt.mp (h j ⟨hne, hj⟩)

variable [NeZero n]

theorem pickMass_eq_wins {i : Fin n} (hi : 0 < p i) (c : Fin n → ℝ) :
    pickMass (gaussianSpace n) (rule p (fun j x => x j) c) i =
      (gaussianSpace n {x | Wins p (fun j => x j + c j) i}).toReal := by
  let r := fun j => if 0 < p j then j else i
  have hr : Active p r := by
    refine ⟨?_, fun j hj => if_pos hj⟩
    intro j
    unfold r
    split <;> assumption
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [rule_wins (canonical_scores n).2.2 hr c] with x hx
  apply propext
  change rule p (fun j y => y j) c x = i ↔ Wins p (fun j => x j + c j) i
  exact ⟨fun he => he ▸ hx, fun h => hx.unique h⟩

theorem pickMass_gaussian_integral {i : Fin n} (hi : 0 < p i) (c : Fin n → ℝ) :
    pickMass (gaussianSpace n) (rule p (fun j x => x j) c) i =
      ∫ t, ∏ j ∈ (positiveSupport p).erase i, gaussianPhi (t + c i - c j) ∂gaussianReal 0 1 := by
  let S := {x : Fin n → ℝ | Wins p (fun j => x j + c j) i}
  have hS : MeasurableSet S :=
    wins_measurable (Z := fun j (x : Fin n → ℝ) => x j) (fun j => measurable_pi_apply j) p c i
  have hB := hS.preimage (refresh_measurable i)
  rw [pickMass_eq_wins hi c]
  conv_lhs => rw [← refresh_map i, Measure.map_apply (refresh_measurable i) hS,
    Measure.prod_apply hB, ← integral_toReal (measurable_measure_prod_mk_left hB).aemeasurable
      (Filter.Eventually.of_forall (fun _ => (measure_ne_top _ _).lt_top))]
  apply integral_congr_ae
  filter_upwards with t
  unfold S
  rw [refreshed_winning_slice hi c t, canonical_rectangle n ((positiveSupport p).erase i)
    (fun j => Iio (t + c i - c j)), ENNReal.toReal_prod]
  rfl

theorem pickMass_gaussian_full (hp : ∀ j, 0 < p j) (c : Fin n → ℝ) (i : Fin n) :
    pickMass (gaussianSpace n) (rule p (fun j x => x j) c) i =
      ∫ t, ∏ j ∈ Finset.univ.erase i, gaussianPhi (t + c i - c j) ∂gaussianReal 0 1 := by
  have hs : positiveSupport p = Finset.univ := by ext j; simp [mem_positiveSupport, hp j]
  rw [pickMass_gaussian_integral (hp i) c, hs]

end Selection
