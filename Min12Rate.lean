import PathDiagonal
import WinnerDerivative

noncomputable section
open Set Real MeasureTheory Filter ProbabilityTheory
open scoped Topology
namespace Selection

variable {n : ℕ} {p c ξ z : Fin n → ℝ} {r : Fin n → Fin n} {k : Fin n}

theorem min12_stable {t : ℝ} (h : Wins p (fun i => z i + variationOffset c ξ t i) k) :
    ∀ᶠ s in 𝓝 t, Wins p (fun i => z i + variationOffset c ξ s i) k := by
  have hc (i : Fin n) : Continuous (fun s => z i + variationOffset c ξ s i) := by
    unfold variationOffset
    fun_prop
  have hs : ∀ᶠ s in 𝓝 t, ∀ j, 0 < p j → j ≠ k →
      z j + variationOffset c ξ s j < z k + variationOffset c ξ s k := by
    apply eventually_all.mpr
    intro j
    by_cases hj : 0 < p j ∧ j ≠ k
    · have ho := isOpen_lt (hc j) (hc k)
      have hz : t ∈ {s | z j + variationOffset c ξ s j < z k + variationOffset c ξ s k} :=
        h.2 j hj.1 hj.2
      exact (ho.eventually_mem hz).mono fun _ ht _ _ => ht
    exact Eventually.of_forall fun _ hj' hn => (hj ⟨hj',hn⟩).elim
  exact hs.mono fun _ ht => ⟨h.1,ht⟩

variable [NeZero n]

def min12Line (r : Fin n → Fin n) (c ξ : Fin n → ℝ) (s : ℝ) (z : Fin n → ℝ) :=
  topValue (fun i => z (r i) + variationOffset c ξ s (r i))

theorem min12_lipschitz (r : Fin n → Fin n) (c ξ z : Fin n → ℝ) :
    LipschitzWith (Real.nnabs ‖ξ‖) (fun t => min12Line r c ξ t z) := by
  have hb (t s : ℝ) : min12Line r c ξ t z ≤ min12Line r c ξ s z + ‖ξ‖*|t-s| := by
    apply topValue_add_bound
    intro i
    have hi : |ξ (r i)| ≤ ‖ξ‖ := norm_le_pi_norm ξ (r i)
    have hh := (le_abs_self (ξ (r i)*(t-s))).trans_eq (abs_mul _ _)
    unfold variationOffset
    linarith only [hh,mul_le_mul_of_nonneg_right hi (abs_nonneg (t-s))]
  apply LipschitzWith.of_dist_le_mul
  intro t s
  rw [Real.dist_eq, Real.dist_eq, Real.coe_nnabs, abs_of_nonneg (norm_nonneg ξ), abs_le]
  have h := hb s t
  rw [abs_sub_comm] at h
  constructor <;> linarith only [h,hb t s]

def min12Mass (p c ξ : Fin n → ℝ) (s : ℝ) :=
  pickMass (gaussianSpace n) (rule p (fun j x => x j) (variationOffset c ξ s))

theorem min12_rate (hr : Active p r) (c ξ : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (variationB r c ξ) (∑ i, min12Mass p c ξ t i * ξ i) t := by
  let I := rule p (fun j (x : Fin n → ℝ) => x j) (variationOffset c ξ t)
  have hI : Measurable I := rule_measurable (fun j => measurable_pi_apply j) _ _
  have hf (s : ℝ) : Integrable (min12Line r c ξ s) (gaussianSpace n) :=
    faceB_int (canonical_scores n).1 r _
  have hd : ∀ᵐ z ∂gaussianSpace n, HasDerivAt (fun s => min12Line r c ξ s z)
      (ξ (I z)) t := by
    filter_upwards [rule_wins (canonical_scores n).2.2 hr (variationOffset c ξ t)] with z hz
    have he : HasDerivAt (fun s => z (I z) + variationOffset c ξ s (I z)) (ξ (I z)) t := by
      simpa only [variationOffset,one_mul] using
        ((((hasDerivAt_id' t).mul_const (ξ (I z))).const_add (c (I z))).const_add (z (I z)))
    exact he.congr_of_eventuallyEq ((min12_stable hz).mono fun _ hs => hs.top hr)
  have hmeas : Measurable (fun z => ξ (I z)) := (measurable_of_finite ξ).comp hI
  have hh := (hasDerivAt_integral_of_dominated_loc_of_lip
    (F := min12Line r c ξ) (bound := fun _ => ‖ξ‖) (F' := fun z => ξ (I z))
    zero_lt_one (Eventually.of_forall fun s => (hf s).aestronglyMeasurable) (hf t)
    hmeas.aestronglyMeasurable
    (Eventually.of_forall fun z => (min12_lipschitz r c ξ z).lipschitzOnWith)
    (integrable_const _) hd).2
  rw [pickExpectation hI] at hh
  exact hh

end Selection
