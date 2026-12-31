import GaussianCandidates

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

open MeasureTheory ProbabilityTheory
variable {n : ℕ} {p c : Fin n → ℝ} {i : Fin n}

def orbit11Wins (p c : Fin n → ℝ) (i : Fin n) :=
  {x : Fin n → ℝ | Wins p (fun j => x j + c j) i}

def orbit11Term (p c : Fin n → ℝ) (i : Fin n) :=
  (orbit11Wins p c i).indicator (fun x => x i)

theorem orbit11_wins_meas (p c : Fin n → ℝ) (i : Fin n) :
    MeasurableSet (orbit11Wins p c i) :=
  wins_measurable (Z := fun j (x : Fin n → ℝ) => x j) (fun j => measurable_pi_apply j) p c i

theorem orbit11_term_int [NeZero n] (p c : Fin n → ℝ) (i : Fin n) :
    Integrable (orbit11Term p c i) (gaussianSpace n) :=
  ((canonical_scores n).1 i).indicator (orbit11_wins_meas _ _ _)

theorem orbit11_slice (hi : 0 < p i) (c : Fin n → ℝ) (t : ℝ) :
    (∫ x, orbit11Term p c i (refreshCoordinate i (t,x)) ∂gaussianSpace n) =
      (∏ j ∈ (positiveSupport p).erase i, gaussianPhi (t+c i-c j)) * t := by
  let E := Prod.mk t ⁻¹' (refreshCoordinate i ⁻¹' orbit11Wins p c i)
  have hE : MeasurableSet E := ((orbit11_wins_meas p c i).preimage
    (refresh_measurable i)).preimage (measurable_const.prod_mk measurable_id)
  have he : (fun x => orbit11Term p c i (refreshCoordinate i (t,x))) =
      E.indicator (fun _ => t) := by
    ext x
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx,orbit11Term,indicator_of_mem
        (show refreshCoordinate i (t,x) ∈ orbit11Wins p c i from hx)]
      simp [refreshCoordinate]
    rw [indicator_of_not_mem hx,orbit11Term,indicator_of_not_mem
      (show refreshCoordinate i (t,x) ∉ orbit11Wins p c i from hx)]
  rw [he,integral_indicator_const t hE,smul_eq_mul]
  change (gaussianSpace n E).toReal * t = _
  unfold E orbit11Wins
  rw [refreshed_winning_slice hi,canonical_rectangle n ((positiveSupport p).erase i)
    (fun j => Iio (t + c i - c j)), ENNReal.toReal_prod]
  rfl

variable [NeZero n]

theorem orbit11_term_score (hi : 0 < p i) (c : Fin n → ℝ) :
    (∫ x, orbit11Term p c i x ∂gaussianSpace n) =
      ∫ t, gaussianK p c t * gaussianOmega (t-c i) * (t-c i) := by
  let g := orbit11Term p c i
  have hg : Integrable g (((gaussianReal 0 1).prod (gaussianSpace n)).map
      (refreshCoordinate i)) := by
    rw [refresh_map]
    exact orbit11_term_int _ _ _
  have h : (∫ x, g x ∂gaussianSpace n) =
      ∫ t, (∏ j ∈ (positiveSupport p).erase i, gaussianPhi (t+c i-c j)) * t ∂gaussianReal 0 1 := by
    conv_lhs => rw [← refresh_map i,integral_map
       (refresh_measurable i).aemeasurable hg.aestronglyMeasurable]
    refine (integral_prod _ (hg.comp_measurable (refresh_measurable i))).trans ?_
    exact integral_congr_ae (ae_of_all _ (orbit11_slice hi c))
  change (∫ x, g x ∂gaussianSpace n) = _
  rw [h,integral_stdGaussian_density]
  conv_lhs => rw [← integral_sub_right_eq_self _ (c i)]
  apply integral_congr_ae
  filter_upwards with t
  rw [gaussianK_mul_omega hi]
  simp only [sub_add_cancel,mul_assoc]

theorem orbit11_trial_sum (hp : Law p) (c : Fin n → ℝ) :
    trialReward p c = ∑ i ∈ positiveSupport p,
      ∫ t, gaussianK p c t * gaussianOmega (t-c i) * (t-c i) := by
  obtain ⟨r,hr⟩ := active_exists hp
  have hsum : (∑ i ∈ positiveSupport p, ∫ x, orbit11Term p c i x ∂gaussianSpace n) =
      ∑ i ∈ positiveSupport p, ∫ t, gaussianK p c t * gaussianOmega (t-c i) * (t-c i) :=
    Finset.sum_congr rfl fun _ hi => orbit11_term_score (mem_positiveSupport.mp hi) c
  rw [← hsum,← integral_finset_sum _ (fun i _ => orbit11_term_int p c i)]
  apply integral_congr_ae
  filter_upwards [rule_wins (canonical_scores n).2.2 hr c] with x hx
  let i := rule p (fun j y => y j) c x
  have hi : i ∈ positiveSupport p := mem_positiveSupport.mpr hx.1
  rw [Finset.sum_eq_single_of_mem i hi]
  · exact (indicator_of_mem (show x ∈ orbit11Wins p c i from hx) (fun z => z i)).symm
  intro j _ hj
  exact indicator_of_not_mem (show x ∉ orbit11Wins p c j from
    fun h => hj (hx.unique h).symm) (fun z => z j)

end Selection
