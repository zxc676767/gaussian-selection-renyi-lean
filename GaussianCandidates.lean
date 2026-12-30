import MinPricing
import MaxPricing
import ScoreIntegralDensity

/-! Reduction for global extrema at arbitrary finite n. The defining
equations below only use probabilities, powers and univariate integrals.
No bound on the number of distinct probabilities is assumed. -/
noncomputable section
open MeasureTheory
namespace Selection

variable {n : ℕ} {α h : ℝ} {p v : Fin n → ℝ}

/-- A normalized solution of the integral equations on the support.
The offsets at missing coordinates have no effect. -/
structure PriceSolution (α h : ℝ) (p v : Fin n → ℝ) : Prop where
  law : Law p
  level : entropy α p = h
  top : ∃ i, 0 < p i ∧ v i = 0
  price : ∃ T η : ℝ, 0 < T ∧ ∀ i, 0 < p i → v i ≤ 0 ∧ v i = η + T * p i ^ (α-1)
  mass : ∀ i, 0 < p i → p i = gaussianJ p v (v i)

variable [NeZero n]

def trialReward (p v : Fin n → ℝ) :=
  reward (gaussianSpace n) (fun i x => x i) (rule p (fun i x => x i) v)

theorem PriceSolution.realized (hs : PriceSolution α h p v) :
    pickMass (gaussianSpace n) (rule p (fun i x => x i) v) = p := by
  obtain ⟨r, hr⟩ := active_exists hs.law
  ext i
  rcases (hs.law.1 i).eq_or_lt with hi | hi
  · have hz : gaussianSpace n {x | rule p (fun j y => y j) v x = i} = 0 := by
      apply measure_mono_null _ (ae_iff.mp (rule_wins (canonical_scores n).2.2 hr v))
      intro x hx hw
      have he : rule p (fun j y => y j) v x = i := hx
      exact (show 0 < p i from he ▸ hw.1).ne hi
    simpa [pickMass, hz] using hi
  exact (pickMass_gaussianJ hi v).trans (hs.mass i hi).symm

theorem PriceSolution.value (hs : PriceSolution α h p v) :
    trialReward p v = gaussianWidth p := by
  obtain ⟨r, hr⟩ := active_exists hs.law
  obtain ⟨hz, _, ht⟩ := canonical_scores n
  have hm := rule_measurable (Z := fun i (x : Fin n → ℝ) => x i)
    (fun i => measurable_pi_apply i) p v
  have he := (reward_eq_faceCost_iff hz ht hs.law hr hm hs.realized v).mpr
    (Filter.EventuallyEq.refl _ _)
  exact le_antisymm (reward_le_width hz hm hs.realized)
    ((width_le_faceCost hz hs.law hr v).trans_eq he.symm)

theorem min_solution (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hm : IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    ∃ v, PriceSolution α h p v := by
  subst h
  obtain ⟨r,hr⟩ := active_exists hp
  obtain ⟨v,η,T,hT,htop,_,hmass,hprice⟩ := gaussian_min_normalized ha hp hr hm
  exact ⟨v,hp,rfl,htop,⟨T,η,hT,hprice⟩,calibrated_gaussianJ hmass⟩

theorem max_solution (ha : 1 < α) (hh : 0 < h) (ht : h < Real.log n)
    (hp : Law p) (he : entropy α p = h)
    (hm : IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p) :
    ∃ v, PriceSolution α h p v ∧ ∀ i, 0 < p i := by
  obtain ⟨v,T,η,hT,hpos,⟨i,hi⟩,hv,hmass⟩ := gaussian_max_pricing hp ha hh ht he hm
  exact ⟨v, ⟨hp,he,⟨i,hpos i,hi⟩,⟨T,η,hT,fun j _ => hv j⟩,
    calibrated_gaussianJ hmass⟩, hpos⟩


theorem global_min_iff_integral_test (ha : 1 < α) (hp : Law p) (he : entropy α p = h) :
    IsMinOn gaussianWidth {q | Law q ∧ entropy α q = h} p ↔
      ∃ v, PriceSolution α h p v ∧
        ∀ q w : Fin n → ℝ, PriceSolution α h q w → trialReward p v ≤ trialReward q w := by
  constructor
  · intro hm
    obtain ⟨v,hv⟩ := min_solution ha hp he hm
    refine ⟨v,hv,fun q w hw => ?_⟩
    rw [hv.value, hw.value]
    exact isMinOn_iff.mp hm q ⟨hw.law,hw.level⟩
  rintro ⟨v,hv,hcmp⟩
  obtain ⟨q,_,hq,hq',_,_,hb⟩ := gaussianWidth_extrema (n := n) ha
    ⟨(entropy_nonneg hp ha).trans_eq he,he.symm.trans_le (entropy_le_log hp ha)⟩
  have hm : IsMinOn gaussianWidth {r | Law r ∧ entropy α r = h} q :=
    isMinOn_iff.mpr fun r hr => (hb r hr.1 hr.2).1
  obtain ⟨w,hw⟩ := min_solution ha hq hq' hm
  have hl := hcmp q w hw
  rw [hv.value, hw.value] at hl
  exact isMinOn_iff.mpr fun r hr => hl.trans (isMinOn_iff.mp hm r hr)

theorem global_max_iff_integral_test (ha : 1 < α) (hh : 0 < h) (ht : h < Real.log n)
    (hp : Law p) (he : entropy α p = h) :
    IsMaxOn gaussianWidth {q | Law q ∧ entropy α q = h} p ↔
      ∃ v, PriceSolution α h p v ∧ (∀ i, 0 < p i) ∧
        ∀ q w : Fin n → ℝ, PriceSolution α h q w → (∀ i, 0 < q i) → trialReward q w ≤ trialReward p v := by
  constructor
  · intro hm
    obtain ⟨v,hv,hpos⟩ := max_solution ha hh ht hp he hm
    refine ⟨v,hv,hpos,fun q w hw _ => ?_⟩
    rw [hv.value, hw.value]
    exact isMaxOn_iff.mp hm q ⟨hw.law,hw.level⟩
  rintro ⟨v,hv,_,hcmp⟩
  obtain ⟨_,q,_,_,hq,hq',hb⟩ := gaussianWidth_extrema (n := n) ha ⟨hh.le, ht.le⟩
  have hm : IsMaxOn gaussianWidth {r | Law r ∧ entropy α r = h} q :=
    isMaxOn_iff.mpr fun r hr => (hb r hr.1 hr.2).2
  obtain ⟨w,hw,hpos⟩ := max_solution ha hh ht hq hq' hm
  have hl := hcmp q w hw hpos
  rw [hv.value, hw.value] at hl
  exact isMaxOn_iff.mpr fun r hr => (isMaxOn_iff.mp hm r hr).trans hl

end Selection
