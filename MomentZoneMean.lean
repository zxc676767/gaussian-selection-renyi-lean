import MomentZoneDerivative
import TiltSharp

/-! Positive truncation masses and first moments for each finite cutoff,
and the terminal strict bound for the actual translated Gaussian score. -/
noncomputable section
open MeasureTheory Set
namespace Selection

def momentZoneF (G : ℝ → ℝ) (b y : ℝ) :=
  ∫ t in Ioi b, G t * gaussianOmega (t-y)

def momentZoneM (G : ℝ → ℝ) (b y : ℝ) :=
  ∫ t in Ioi b, G t * (gaussianOmega (t-y) * millsL (t-y))

def momentZoneMean (G : ℝ → ℝ) (b y : ℝ) :=
  momentZoneM G b y / momentZoneF G b y

theorem momentZone_tail_pos {f : ℝ → ℝ} (hi : Integrable f) (hp : ∀ t, 0 < f t) (b : ℝ) :
    0 < ∫ t in Ioi b, f t := by
  have hn : 0 ≤ (Ioi b).indicator f := by
    intro t
    by_cases ht : t ∈ Ioi b
    · exact (hp t).le.trans_eq (indicator_of_mem ht f).symm
    exact (indicator_of_not_mem ht f).symm.le
  rw [← integral_indicator measurableSet_Ioi]
  apply (integral_pos_iff_support_of_nonneg hn (hi.indicator measurableSet_Ioi)).mpr
  have hs : Ioi b ⊆ Function.support ((Ioi b).indicator f) := by
    intro t ht
    rw [Function.mem_support,indicator_of_mem ht]
    exact (hp t).ne'
  apply lt_of_lt_of_le _ (measure_mono hs)
  rw [Real.volume_Ioi]
  exact ENNReal.zero_lt_top

variable {G : ℝ → ℝ}

theorem momentZoneF_pos (hg : MomentZoneKernel G) (b y : ℝ) :
    0 < momentZoneF G b y :=
  momentZone_tail_pos (hg.2.2 y) (fun t => mul_pos (hg.2.1 t) (gaussianOmega_pos _)) b

theorem momentZoneM_pos (hg : MomentZoneKernel G) (b y : ℝ) :
    0 < momentZoneM G b y :=
  momentZone_tail_pos (momentZone_first hg y).1 (fun t =>
    mul_pos (hg.2.1 t) (mul_pos (gaussianOmega_pos _) (millsL_pos _))) b

theorem momentZoneMean_pos (hg : MomentZoneKernel G) (b y : ℝ) :
    0 < momentZoneMean G b y :=
  div_pos (momentZoneM_pos hg b y) (momentZoneF_pos hg b y)

theorem momentZone_gaussian_tail {n : ℕ} {p : Fin n → ℝ} (hp : Law p)
    (v : Fin n → ℝ) (z y : ℝ) :
    let J := fun t => gaussianJ p v (z+t)
    0 < J y ∧ 0 < deriv J y ∧
    (deriv J y / J y)^2 - 1 < deriv (deriv J) y / J y := by
  have he : deriv (fun t => gaussianJ p v (z+t)) = fun s => deriv (gaussianJ p v) (z+s) :=
    funext fun s => (tilt_translate (gaussianJ_differentiable hp v) z s).deriv
  dsimp only
  rw [he,(tilt_translate (gaussianJ_twice hp v) z y).deriv]
  refine ⟨gaussianJ_pos hp v _,gaussianJ_deriv_pos hp v _,?_⟩
  have h := gaussianM_deriv_lt_one hp v (-(z+y))
  rw [(gaussianM_hasDerivAt hp (gaussianJ_twice hp v) _).deriv,gaussianM,neg_neg] at h
  linarith only [h]

end Selection
