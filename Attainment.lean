import WinnerDerivative
import FaceMinimum
import WidthFace
import WidthContinuity
import StrictWidth

/-! The original optimization problem, including zero-mass coordinates.
Every prescribed probability vector is realized by a measurable optimizer,
which is unique up to equality almost everywhere. -/
noncomputable section
open MeasureTheory Filter
namespace Selection
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} [NeZero n]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Fin n → Ω → ℝ}
  {p : Fin n → ℝ} {r : Fin n → Fin n} {I : Ω → Fin n}

def reward (μ : Measure Ω) (Z : Fin n → Ω → ℝ) (I : Ω → Fin n) : ℝ :=
  ∫ ω, Z (I ω) ω ∂μ

def rewards (μ : Measure Ω) (Z : Fin n → Ω → ℝ) (p : Fin n → ℝ) : Set ℝ :=
  {a | ∃ I : Ω → Fin n, Measurable I ∧ pickMass μ I = p ∧ reward μ Z I = a}

omit [NeZero n] in
theorem mass_law (μ : Measure Ω) [IsProbabilityMeasure μ] (hm : Measurable I) :
    Law (pickMass μ I) :=
  ⟨pickMass_nonneg μ I, pickMass_sum μ hm⟩

omit [NeZero n] in
theorem active_ae (hp : Law p) (hI : pickMass μ I = p) :
    ∀ᵐ ω ∂μ, 0 < p (I ω) := by
  have hu : ∀ᵐ ω ∂μ, ∀ i, I ω = i → 0 < p i := by
    apply ae_all_iff.mpr
    intro i
    rcases (hp.1 i).eq_or_lt with h | h
    · have hz : μ {ω | I ω = i} = 0 := by
        have he : pickMass μ I i = 0 := (congrFun hI i).trans h.symm
        exact (ENNReal.toReal_eq_zero_iff _).mp he |>.resolve_right (measure_ne_top _ _)
      apply ae_iff.mpr
      exact measure_mono_null (fun ω hw => by
        by_contra hn
        exact hw fun hi => (hn hi).elim) hz
    exact Eventually.of_forall fun _ _ => h
  exact hu.mono fun ω hw => hw _ rfl

theorem reward_le_width (hZ : ∀ i, Integrable (Z i) μ) (hm : Measurable I)
    (hI : pickMass μ I = p) : reward μ Z I ≤ width μ Z p := by
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨c, rfl⟩
  rw [← hI]
  exact selectionBound hZ hm c


theorem reward_eq_faceCost_iff (hZ : ∀ i, Integrable (Z i) μ) (ht : TieFree μ Z)
    (hp : Law p) (hr : Active p r) (hm : Measurable I) (hI : pickMass μ I = p)
    (c : Fin n → ℝ) :
    reward μ Z I = cost μ Z r p c ↔ I =ᵐ[μ] rule p Z c := by
  let U := fun ω => topValue (fun i => Z (r i) ω + c (r i))
  let V := fun ω => Z (I ω) ω + c (I ω)
  have hu : Integrable U μ := faceB_int hZ r c
  have hv : Integrable V μ := shiftedIntegrable hZ hm c
  have hdiff : 0 ≤ᵐ[μ] U - V := by
    filter_upwards [active_ae hp hI] with ω hω
    have hw := le_topValue (fun i => Z (r i) ω + c (r i)) (I ω)
    rw [hr.2 _ hω] at hw
    exact sub_nonneg.mpr hw
  have hs := shiftedPick hZ hm c
  rw [hI] at hs
  rw [reward, cost, eq_sub_iff_add_eq, ← hs]
  change (∫ ω, V ω ∂μ) = (∫ ω, U ω ∂μ) ↔ _
  constructor
  · intro he
    have h0 : (∫ ω, U ω - V ω ∂μ) = 0 := by rw [integral_sub hu hv, he, sub_self]
    have hae := (integral_eq_zero_iff_of_nonneg_ae hdiff (hu.sub hv)).mp h0
    filter_upwards [hae, active_ae hp hI, rule_wins ht hr c] with ω heq hi hw
    by_contra hn
    have hlt := hw.2 (I ω) hi hn
    have htop : U ω = V ω := sub_eq_zero.mp heq
    exact hlt.ne (htop.symm.trans (hw.top hr))
  · intro he
    apply integral_congr_ae
    filter_upwards [he, rule_wins ht hr c] with ω hω hw
    change Z (I ω) ω + c (I ω) = U ω
    rw [hω]
    exact (hw.top hr).symm


theorem prescribed_selection (hZ : ∀ i, Integrable (Z i) μ)
    (hm : ∀ i, Measurable (Z i)) (hz : Centered μ Z) (ht : TieFree μ Z)
    (hp : Law p) :
    ∃ c, pickMass μ (rule p Z c) = p ∧ reward μ Z (rule p Z c) = width μ Z p ∧
      ∀ J, Measurable J → pickMass μ J = p →
        (reward μ Z J = width μ Z p ↔ J =ᵐ[μ] rule p Z c) := by
  obtain ⟨r, hr⟩ := active_exists hp
  obtain ⟨c, hc⟩ := face_minimum hZ hz hp hr
  have hmass := minimizing_mass hZ hm ht hr c hc
  have hrule := rule_measurable hm p c
  have hcost := (reward_eq_faceCost_iff hZ ht hp hr hrule hmass c).mpr
    (EventuallyEq.refl _ _)
  have he : width μ Z p = cost μ Z r p c :=
    le_antisymm (width_le_faceCost hZ hp hr c)
      (hcost.symm.trans_le (reward_le_width hZ hrule hmass))
  refine ⟨c, hmass, hcost.trans he.symm, fun J hJ hJp => ?_⟩
  rw [he]
  exact reward_eq_faceCost_iff hZ ht hp hr hJ hJp c


/-- Strong duality with no assumption of an existing rule of mass p. -/
theorem width_isGreatest (hZ : ∀ i, Integrable (Z i) μ)
    (hm : ∀ i, Measurable (Z i)) (hz : Centered μ Z) (ht : TieFree μ Z)
    (hp : Law p) : IsGreatest (rewards μ Z p) (width μ Z p) := by
  obtain ⟨c, hc, he, _⟩ := prescribed_selection hZ hm hz ht hp
  refine ⟨⟨rule p Z c, rule_measurable hm p c, hc, he⟩, ?_⟩
  rintro _ ⟨I, hI, hIp, rfl⟩
  exact reward_le_width hZ hI hIp

theorem width_eq_sup (hZ : ∀ i, Integrable (Z i) μ) (hm : ∀ i, Measurable (Z i))
    (hz : Centered μ Z) (ht : TieFree μ Z) (hp : Law p) :
    width μ Z p = sSup (rewards μ Z p) :=
  (width_isGreatest hZ hm hz ht hp).csSup_eq.symm

/-- Extremal *best achievable* rewards, with actual optimal rules at both ends. -/
theorem entropy_selection_extrema (hZ : ∀ i, Integrable (Z i) μ)
    (hm : ∀ i, Measurable (Z i)) (hz : Centered μ Z) (ht : TieFree μ Z)
    {α h : ℝ} (ha : 1 < α) (hh : h ∈ Set.Icc 0 (Real.log n)) :
    ∃ I J : Ω → Fin n, Measurable I ∧ Measurable J ∧
      entropy α (pickMass μ I) = h ∧ entropy α (pickMass μ J) = h ∧
      IsGreatest (rewards μ Z (pickMass μ I)) (reward μ Z I) ∧
      IsGreatest (rewards μ Z (pickMass μ J)) (reward μ Z J) ∧
      ∀ p, Law p → entropy α p = h →
        reward μ Z I ≤ sSup (rewards μ Z p) ∧ sSup (rewards μ Z p) ≤ reward μ Z J := by
  obtain ⟨p, q, hp, hp', hq, hq', he⟩ := width_extrema hZ hz ha hh
  obtain ⟨I, hI, hi, ei⟩ := (width_isGreatest hZ hm hz ht hp).1
  obtain ⟨J, hJ, hj, ej⟩ := (width_isGreatest hZ hm hz ht hq).1
  refine ⟨I, J, hI, hJ, ?_⟩
  rw [hi, hj, ei, ej]
  refine ⟨hp', hq', width_isGreatest hZ hm hz ht hp, width_isGreatest hZ hm hz ht hq, ?_⟩
  intro v hv hev
  rw [← width_eq_sup hZ hm hz ht hv]
  exact he v hv hev

theorem width_strictConcaveOn (hZ : ∀ i, Integrable (Z i) μ) (hm : ∀ i, Measurable (Z i))
    (hz : Centered μ Z) (ht : TieFree μ Z) :
    StrictConcaveOn ℝ {p | Law p} (width μ Z) :=
  width_strictConcaveOn_of_face_injective hZ hz hm ht (fun {_} => face_injective)

end Selection
