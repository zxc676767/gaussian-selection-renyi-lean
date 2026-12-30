import Attainment
import Canonical
import BinaryLaw
import EntropyEnvelope
import EntropyFloor

/-! The paper's objective on the actual standard Gaussian product.
The two-dimensional classification uses no restriction on the shape of the law. -/
noncomputable section
open MeasureTheory ProbabilityTheory
namespace Selection
variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {α h : ℝ}

def gaussianWidth (p : Fin n → ℝ) :=
  width (gaussianSpace n) (fun i x => x i) p

theorem gaussianWidth_isGreatest (hp : Law p) :
    IsGreatest (rewards (gaussianSpace n) (fun i x => x i) p) (gaussianWidth p) := by
  obtain ⟨hi, hz, ht⟩ := canonical_scores n
  exact width_isGreatest hi (fun i => measurable_pi_apply i) hz ht hp

/-- The optimizer is unique even on an enlarged space permitting randomization. -/
theorem gaussian_selector {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Fin n → Ω → ℝ} (hm : ∀ i, Measurable (Z i))
    (hind : iIndepFun (fun _ => inferInstance) Z μ)
    (hG : ∀ i, μ.map (Z i) = gaussianReal 0 1) (hp : Law p) :
    ∃ I, Measurable I ∧ pickMass μ I = p ∧ reward μ Z I = gaussianWidth p ∧
      ∀ J, Measurable J → pickMass μ J = p →
        reward μ Z J ≤ gaussianWidth p ∧ (reward μ Z J = gaussianWidth p ↔ J =ᵐ[μ] I) := by
  obtain ⟨hi, hz, ht⟩ := standardGaussianScores hG hind
  obtain ⟨c, hmass, he, hu⟩ := prescribed_selection hi hm hz ht hp
  have hw : width μ Z p = gaussianWidth p := width_canonical hm hind hG p
  rw [← hw]
  exact ⟨_, rule_measurable hm p c, hmass, he,
    fun J hJ hJp => ⟨reward_le_width hi hJ hJp, hu J hJ hJp⟩⟩

theorem gaussianWidth_continuous (n : ℕ) [NeZero n] :
    ContinuousOn gaussianWidth {p : Fin n → ℝ | Law p} :=
  width_continuousOn (canonical_scores n).1 (canonical_scores n).2.1

theorem gaussianWidth_strictConcave (n : ℕ) [NeZero n] :
    StrictConcaveOn ℝ {p : Fin n → ℝ | Law p} gaussianWidth :=
  width_strictConcaveOn (canonical_scores n).1 (fun i => measurable_pi_apply i)
    (canonical_scores n).2.1 (canonical_scores n).2.2

theorem gaussianWidth_perm (p : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    gaussianWidth (p ∘ σ) = gaussianWidth p :=
  width_perm (fun i => measurable_pi_apply i) (canonical_exchangeable n) σ p


theorem gaussianWidth_extrema (ha : 1 < α) (hh : h ∈ Set.Icc 0 (Real.log n)) :
    ∃ p q : Fin n → ℝ, Law p ∧ entropy α p = h ∧ Law q ∧ entropy α q = h ∧
      ∀ r : Fin n → ℝ, Law r → entropy α r = h →
        gaussianWidth p ≤ gaussianWidth r ∧ gaussianWidth r ≤ gaussianWidth q :=
  width_extrema (canonical_scores n).1 (canonical_scores n).2.1 ha hh

theorem gaussian_cap (ha : 1 < α) (hh : h ∈ Set.Icc 0 (Real.log n)) (hp : Law p) :
    (entropy α p ≤ h ∧ IsMaxOn gaussianWidth {q | Law q ∧ entropy α q ≤ h} p) ↔
      (entropy α p = h ∧ IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :=
  entropy_cap_max_iff (gaussianWidth_strictConcave n) gaussianWidth_perm
    (gaussianWidth_continuous n) ha hh hp

theorem gaussian_floor (ha : 1 < α) (hh : 0 ≤ h) (hp : Law p) :
    (h ≤ entropy α p ∧ IsMinOn gaussianWidth {q | Law q ∧ h ≤ entropy α q} p) ↔
      (entropy α p = h ∧ IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :=
  entropy_floor_minimizers_iff ha hh (gaussianWidth_strictConcave n)
    ((gaussianWidth_continuous n).mono fun _ hq => hq.1) hp


theorem gaussian_binary (ha : 1 < α) (hh : h ∈ Set.Icc 0 (Real.log 2)) :
    ∃! p : Fin 2 → ℝ, Law p ∧ entropy α p = h ∧ p 1 ≤ p 0 ∧
      IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p ∧
      IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p :=
  binaryExtremaExist ha hh (fun p _ => gaussianWidth_perm p)

theorem gaussian_binary_constant (ha : 1 < α) {p q : Fin 2 → ℝ} (hp : Law p)
    (hq : Law q) (he : entropy α p = entropy α q) : gaussianWidth p = gaussianWidth q :=
  binaryInvariantConstant ha (fun p _ => gaussianWidth_perm p) hp hq he


/-- Both best-reward extrema increase strictly, including at the endpoints. -/
theorem gaussian_min_strict {q : Fin n → ℝ} (ha : 1 < α)
    (hp : Law p) (hq : Law q) (hlt : entropy α p < entropy α q)
    (hmin : IsMinOn gaussianWidth {r | Law r ∧ entropy α r = entropy α p} p) :
    gaussianWidth p < gaussianWidth q := by
  have hh := entropy_nonneg hp ha
  have hm := ((gaussian_floor ha hh hp).mpr ⟨rfl, hmin⟩).2
  refine lt_of_le_of_ne (isMinOn_iff.mp hm q ⟨hq, hlt.le⟩) ?_
  intro he
  have hm' : IsMinOn gaussianWidth {r | Law r ∧ entropy α p ≤ entropy α r} q :=
    isMinOn_iff.mpr fun r hr => he.symm.trans_le (isMinOn_iff.mp hm r hr)
  exact hlt.ne ((gaussian_floor ha hh hq).mp ⟨hlt.le, hm'⟩).1.symm

theorem gaussian_max_strict {q : Fin n → ℝ} (ha : 1 < α)
    (hp : Law p) (hq : Law q) (hlt : entropy α p < entropy α q)
    (hmax : IsMaxOn gaussianWidth {r | Law r ∧ entropy α r = entropy α q} q) :
    gaussianWidth p < gaussianWidth q := by
  have hh : entropy α q ∈ Set.Icc 0 (Real.log n) :=
    ⟨entropy_nonneg hq ha, entropy_le_log hq ha⟩
  have hm := ((gaussian_cap ha hh hq).mpr ⟨rfl, hmax⟩).2
  refine lt_of_le_of_ne (isMaxOn_iff.mp hm p ⟨hp, hlt.le⟩) ?_
  intro he
  have hm' : IsMaxOn gaussianWidth {r | Law r ∧ entropy α r ≤ entropy α q} p :=
    isMaxOn_iff.mpr fun r hr => (isMaxOn_iff.mp hm r hr).trans_eq he.symm
  exact hlt.ne ((gaussian_cap ha hh hp).mp ⟨hlt.le, hm'⟩).1

end Selection
