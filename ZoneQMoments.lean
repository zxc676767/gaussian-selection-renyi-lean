import ZoneQMass
import MomentZoneMean

/-! Real truncated moments on arbitrary measurable regions, including
the full integral used for the supporting line through the origin. -/
noncomputable section
open Real Set MeasureTheory
namespace Selection

def zoneQF (G : ℝ → ℝ) (u y : ℝ) :=
  ∫ t in momentZoneCut u y, G t * gaussianOmega (t-y)

def zoneQM (G : ℝ → ℝ) (u y : ℝ) :=
  ∫ t in momentZoneCut u y, G t * (gaussianOmega (t-y) * millsL (t-y))

def zoneQQ (G : ℝ → ℝ) (u y : ℝ) :=
  ∫ t in momentZoneCut u y, G t * (gaussianOmega (t-y) * millsQ (t-y))

theorem zoneQF_mills (G : ℝ → ℝ) (a y : ℝ) :
    zoneQF G (millsL (a-y)) y = momentZoneF G a y := by
  rw [zoneQF,momentZoneCut_mills,momentZoneF]

theorem zoneQM_mills (G : ℝ → ℝ) (a y : ℝ) :
    zoneQM G (millsL (a-y)) y = momentZoneM G a y := by
  rw [zoneQM,momentZoneCut_mills,momentZoneM]

variable {G W : ℝ → ℝ} {y u : ℝ}

theorem zoneQ_center (hk : MomentZoneKernel G)
    (hi : Integrable (fun t => G t * (gaussianOmega (t-y) * W (t-y)))) (u w : ℝ) :
    (∫ t in momentZoneCut u y, momentZoneDiff G W w y t) =
      (∫ t in momentZoneCut u y, G t * (gaussianOmega (t-y) * W (t-y))) - w * zoneQF G u y := by
  have he : momentZoneDiff G W w y = fun t =>
      G t * (gaussianOmega (t-y)*W (t-y)) - w*(G t * gaussianOmega (t-y)) := by
    funext t
    unfold momentZoneDiff
    ring
  rw [he,integral_sub hi.integrableOn ((hk.2.2 y).const_mul w).integrableOn,
    integral_mul_left,zoneQF]

theorem zoneQ_D (hk : MomentZoneKernel G) (u y : ℝ) :
    momentZoneD G u y = zoneQM G u y - u * zoneQF G u y :=
  zoneQ_center hk (W := millsL) (momentZone_first hk y).1 u u

theorem zoneQ_R (hk : MomentZoneKernel G) (u y : ℝ) :
    momentZoneR G u y = zoneQQ G u y - momentZoneQ u * zoneQF G u y :=
  zoneQ_center hk (W := millsQ) (momentZone_second hk y).1 u (momentZoneQ u)

theorem zoneQ_restrict {f : ℝ → ℝ} {B : ℝ} (hi : Integrable f)
    (hp : ∀ t, 0 ≤ f t) (hb : (∫ t, f t) ≤ B) (s : Set ℝ) :
    |∫ t in s, f t| ≤ B := by
  rw [abs_of_nonneg (integral_nonneg hp)]
  exact (setIntegral_le_integral hi (ae_of_all _ hp)).trans hb

theorem zoneQ_moments (hk : MomentZoneKernel G) (hg : ∀ t, G t ≤ gaussianPhi t)
    (hy : y ≤ 3) (s : Set ℝ) :
    |∫ t in s, G t * gaussianOmega (t-y)| ≤ 100 ∧
    |∫ t in s, G t * (gaussianOmega (t-y)*millsL (t-y))| ≤ 100 ∧
    |∫ t in s, G t * (gaussianOmega (t-y)*millsQ (t-y))| ≤ 100 := by
  have hh : y+1 ≤ 4 := by linarith only [hy]
  have hw := zoneQ_mass hk hg hh
  have hl : (∫ t, G t * (gaussianOmega (t-y)*millsL (t-y))) ≤ 25 := by
    have ht (t : ℝ) : G t * (gaussianOmega (t-y)*millsL (t-y)) ≤
        G t * gaussianOmega (t-(y+1)) := by
      rw [show t-(y+1) = t-y-1 by ring]
      exact mul_le_mul_of_nonneg_left (momentZone_omegaL _) (hk.2.1 t).le
    exact (integral_mono (momentZone_first hk y).1 (hk.2.2 (y+1)) ht).trans hw
  have hq : (∫ t, G t * (gaussianOmega (t-y)*millsQ (t-y))) ≤ 100 := by
    have ht (t : ℝ) : G t * (gaussianOmega (t-y)*millsQ (t-y)) ≤
        4 * (G t * gaussianOmega (t-(y+1))) := by
      rw [show t-(y+1) = t-y-1 by ring,mul_left_comm (4:ℝ)]
      exact mul_le_mul_of_nonneg_left (momentZone_omegaQ _) (hk.2.1 t).le
    apply (integral_mono (momentZone_second hk y).1 ((hk.2.2 (y+1)).const_mul 4) ht).trans
    rw [integral_mul_left]
    linarith only [hw]
  refine ⟨zoneQ_restrict (hk.2.2 y) (fun t =>
    (mul_pos (hk.2.1 t) (gaussianOmega_pos _)).le) ?_ s,
    zoneQ_restrict (momentZone_first hk y).1 (fun t =>
    (mul_pos (hk.2.1 t) (mul_pos (gaussianOmega_pos _) (millsL_pos _))).le)
      (hl.trans (by norm_num)) s,
    zoneQ_restrict (momentZone_second hk y).1 (fun t =>
    (mul_pos (hk.2.1 t) (mul_pos (gaussianOmega_pos _) (millsQ_pos _))).le) hq s⟩
  exact (zoneQ_mass hk hg (by linarith only [hy])).trans (by norm_num)

theorem zoneQ_reference {r : ℝ → ℝ} (hr : MomentZoneRate r) (hy : |y| ≤ 3) (u : ℝ) :
    |zoneQF (momentZoneG r) u y| ≤ 100 ∧ |zoneQM (momentZoneG r) u y| ≤ 100 ∧
    |zoneQQ (momentZoneG r) u y| ≤ 100 :=
  zoneQ_moments (momentZoneG_kernel hr) (fun t =>
    (momentZoneG_le hr t).trans (tiltR_bound (by norm_num) t)) (abs_le.mp hy).2 (momentZoneCut u y)

end Selection
