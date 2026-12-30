import MomentZoneDerivative
import MomentZoneDeterminant

/-! The reference supporting line holds for every nonnegative cutoff
in the Mills coordinate. At cutoff zero the region of integration is
the whole real line. -/
noncomputable section
open Real MeasureTheory Set
namespace Selection

def momentZoneDiff (K W : ℝ → ℝ) (w y t : ℝ) :=
  (K t * gaussianOmega (t-y)) * (W (t-y) - w)

def momentZoneCut (u y : ℝ) := {t : ℝ | u < millsL (t-y)}

theorem momentZoneCut_meas (u y : ℝ) : MeasurableSet (momentZoneCut u y) :=
  measurableSet_lt measurable_const (millsL_strict.monotone.measurable.comp
    (measurable_id.sub measurable_const))

theorem momentZoneCut_zero (y : ℝ) : momentZoneCut 0 y = univ :=
  eq_univ_of_forall fun _ => millsL_pos _

theorem momentZoneCut_mills (a y : ℝ) :
    momentZoneCut (millsL (a-y)) y = Ioi a := by
  ext t
  simp only [momentZoneCut,mem_setOf_eq,mem_Ioi,millsL_strict.lt_iff_lt,sub_lt_sub_iff_right]

def momentZoneD (G : ℝ → ℝ) (u y : ℝ) :=
  ∫ t in momentZoneCut u y, momentZoneDiff G millsL u y t

def momentZoneR (G : ℝ → ℝ) (u y : ℝ) :=
  ∫ t in momentZoneCut u y, momentZoneDiff G millsQ (momentZoneQ u) y t

variable {K G W : ℝ → ℝ} {u y : ℝ}

theorem momentZone_diff_int (hk : MomentZoneKernel K)
    (hi : Integrable (fun t => K t * (gaussianOmega (t-y)*W (t-y)))) (w : ℝ) :
    Integrable (momentZoneDiff K W w y) ∧
    (∫ t, momentZoneDiff K W w y t) =
      (∫ t, K t * (gaussianOmega (t-y)*W (t-y))) - w * momentZoneJ K y := by
  have he : momentZoneDiff K W w y = fun t =>
      K t * (gaussianOmega (t-y)*W (t-y)) - w*(K t * gaussianOmega (t-y)) := by
    funext t
    unfold momentZoneDiff
    ring
  rw [he]
  exact ⟨hi.sub ((hk.2.2 y).const_mul w),by
    rw [integral_sub hi ((hk.2.2 y).const_mul w),integral_mul_left,momentZoneJ]⟩

theorem momentZone_point (hk : MomentZoneKernel K) (hg : MomentZoneKernel G)
    (hm : Monotone (fun t => K t / G t)) (hu : 0 ≤ u) (y x t : ℝ) (h : x ≤ t) :
    let A := (momentZoneCut u y).indicator (momentZoneDiff G millsQ (momentZoneQ u) y)
    let B := (momentZoneCut u y).indicator (momentZoneDiff G millsL u y)
    let C := momentZoneDiff K millsQ (momentZoneQ u) y
    let D := momentZoneDiff K millsL u y
    A x*D t + D x*A t ≤ B x*C t + C x*B t := by
  dsimp only
  rcases h.eq_or_lt with h|h
  · subst t
    simp only [Set.indicator,momentZoneDiff]
    split <;> exact le_of_eq (by ring)
  have hxt : x-y < t-y := sub_lt_sub_right h _
  by_cases ht : t ∈ momentZoneCut u y
  · have ht' : u < millsL (t-y) := ht
    rw [indicator_of_mem ht,indicator_of_mem ht]
    by_cases hx : x ∈ momentZoneCut u y
    · rw [indicator_of_mem hx,indicator_of_mem hx]
      have hratio := (div_le_div_iff₀ (hg.2.1 x) (hg.2.1 t)).mp (hm h.le)
      have hw := mul_nonneg (sub_nonneg.mpr hratio)
        (mul_pos (gaussianOmega_pos (x-y)) (gaussianOmega_pos (t-y))).le
      have hc := momentZone_secant hu (show u < millsL (x-y) from hx) hxt
      unfold momentZoneDiff
      linarith only [mul_le_mul_of_nonneg_left hc hw]
    rw [indicator_of_not_mem hx,indicator_of_not_mem hx]
    have ha : millsL (x-y) ≤ u := le_of_not_gt hx
    have hw := mul_pos (mul_pos (hk.2.1 x) (gaussianOmega_pos (x-y)))
      (mul_pos (hg.2.1 t) (gaussianOmega_pos (t-y)))
    unfold momentZoneDiff
    linarith only [mul_le_mul_of_nonneg_left (momentZone_secant_cross ha ht') hw.le]
  have hx : x ∉ momentZoneCut u y := fun hx => ht (lt_trans hx (millsL_strict hxt))
  simp only [indicator_of_not_mem hx,indicator_of_not_mem ht,zero_mul,mul_zero,le_refl]

theorem momentZone_support (hk : MomentZoneKernel K) (hg : MomentZoneKernel G)
    (hm : Monotone (fun t => K t / G t)) (hu : 0 ≤ u) (y : ℝ) :
    momentZoneR G u y * (deriv (momentZoneJ K) y - u * momentZoneJ K y) ≤
      momentZoneD G u y * (deriv (deriv (momentZoneJ K)) y -
        momentZoneQ u * momentZoneJ K y) := by
  obtain ⟨h1,d1⟩ := momentZone_first hk y
  obtain ⟨h2,d2⟩ := momentZone_second hk y
  obtain ⟨i1,e1⟩ := momentZone_diff_int hk (W := millsL) h1 u
  obtain ⟨i2,e2⟩ := momentZone_diff_int hk (W := millsQ) h2 (momentZoneQ u)
  have j1 := (momentZone_diff_int hg (W := millsL) (momentZone_first hg y).1 u).1
  have j2 := (momentZone_diff_int hg (W := millsQ) (momentZone_second hg y).1 (momentZoneQ u)).1
  rw [d2.deriv,d1.deriv,← e1,← e2,momentZoneR,momentZoneD,
    ← integral_indicator (momentZoneCut_meas u y),← integral_indicator (momentZoneCut_meas u y)]
  exact momentZone_symm (j2.indicator (momentZoneCut_meas u y))
    (j1.indicator (momentZoneCut_meas u y)) i2 i1 (momentZone_point hk hg hm hu y)

theorem momentZoneD_pos (hg : MomentZoneKernel G) (u y : ℝ) :
    0 < momentZoneD G u y := by
  have hi := (momentZone_diff_int hg (W := millsL) (momentZone_first hg y).1 u).1
  have hp (t : ℝ) (ht : t ∈ momentZoneCut u y) : 0 < momentZoneDiff G millsL u y t :=
    mul_pos (mul_pos (hg.2.1 t) (gaussianOmega_pos _)) (sub_pos.mpr ht)
  rw [momentZoneD,← integral_indicator (momentZoneCut_meas u y)]
  apply (integral_pos_iff_support_of_nonneg _ (hi.indicator (momentZoneCut_meas u y))).mpr
  · have hs : Ioi (u+y) ⊆ Function.support
        ((momentZoneCut u y).indicator (momentZoneDiff G millsL u y)) := by
      intro t ht
      have h : t ∈ momentZoneCut u y := by
        change u < millsL (t-y)
        unfold millsL
        exact (lt_sub_iff_add_lt.mpr ht).trans (lt_add_of_pos_right _ (gaussianOmega_pos _))
      rw [Function.mem_support,indicator_of_mem h]
      exact (hp t h).ne'
    apply lt_of_lt_of_le _ (measure_mono hs)
    rw [Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  intro t
  by_cases ht : t ∈ momentZoneCut u y
  · rw [indicator_of_mem ht]
    exact (hp t ht).le
  rw [indicator_of_not_mem ht]
  exact le_rfl

theorem momentZoneG_kernel {r : ℝ → ℝ} (hr : MomentZoneRate r) :
    MomentZoneKernel (momentZoneG r) := by
  have hm := (momentZoneG_mono hr).measurable
  refine ⟨hm,momentZoneG_pos r,?_⟩
  intro t
  have hp : Law (fun _ : Fin 1 => (1:ℝ)) := by simp [Law]
  have hi : Integrable (fun s => gaussianPhi s * gaussianOmega (s-t)) := by
    simpa [gaussianK,positiveSupport] using gaussianJ_kernel_integrable hp (fun _ => 0) t
  have hω : Continuous gaussianOmega :=
    continuous_iff_continuousAt.mpr fun s => (gaussianOmega_deriv s).continuousAt
  refine hi.mono' (hm.mul (hω.measurable.comp
    (measurable_id.sub measurable_const))).aestronglyMeasurable ?_
  filter_upwards with s
  rw [norm_of_nonneg (mul_pos (momentZoneG_pos r s) (gaussianOmega_pos _)).le]
  exact mul_le_mul_of_nonneg_right ((momentZoneG_le hr s).trans (tiltR_bound (by norm_num) s))
    (gaussianOmega_pos _).le

variable {n : ℕ} {p v : Fin n → ℝ}

theorem momentZone_translate (p v : Fin n → ℝ) (z : ℝ) :
    momentZoneJ (fun t => gaussianK p v (z+t)) = fun y => gaussianJ p v (z+y) := by
  funext s
  unfold momentZoneJ gaussianJ
  conv_rhs => rw [← integral_add_left_eq_self _ z]
  simp only [add_sub_add_left_eq_sub]

theorem momentZone_gaussian (hp : Law p) {r : ℝ → ℝ} (hr : MomentZoneRate r)
    {z : ℝ} (henv : ∀ t, tiltEnv t * gaussianOmega t ≤
      deriv (fun x => log (gaussianK p v (z+x))) t)
    (hu : 0 ≤ u) (y : ℝ) :
    let J := fun t => gaussianJ p v (z+t)
    momentZoneR (momentZoneG r) u y * (deriv J y - u*J y) ≤
      momentZoneD (momentZoneG r) u y * (deriv (deriv J) y - momentZoneQ u * J y) := by
  have hc : Continuous (gaussianK p v) :=
    continuous_iff_continuousAt.mpr fun s => (fisher_K_deriv p v s).continuousAt
  have hk : MomentZoneKernel (fun t => gaussianK p v (z+t)) := by
    refine ⟨hc.measurable.comp (measurable_const.add measurable_id),fun _ => long_K_pos _ _ _,?_⟩
    intro s
    apply Integrable.of_integral_ne_zero
    change momentZoneJ (fun t => gaussianK p v (z+t)) s ≠ 0
    rw [momentZone_translate]
    exact (gaussianJ_pos hp v _).ne'
  have h := momentZone_support hk (momentZoneG_kernel hr) (momentZone_ratio hr henv) hu y
  rwa [momentZone_translate] at h

end Selection
