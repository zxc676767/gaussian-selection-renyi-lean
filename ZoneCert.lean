import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import ZoneFit
import ZoneBernstein

noncomputable section
open Real Set
namespace Selection

def zoneTol : ℝ := 2*10^40*(3/2:ℝ)^(-383:ℤ)/(3/2-1)

/-- The true test is sampled using y = 3 cos t. The polynomial in the
last identity is written in the Bernstein basis on w = (1 + cos t)/2. -/
def ZoneCertificate (B : ℝ → ℝ) : Prop :=
  ∃ a v d : ℕ → ℝ,
    (∀ t : ℝ, |zoneCosFit 384 a t - B (3*cos t)| ≤ zoneTol) ∧
    (∀ j < 384, |v j-B (3*cos (zoneAngle 384 j))| ≤ 1/10^27) ∧
    (∀ t : ℝ, zoneCosFit 384 (zoneCoeff 384 v) t =
      zoneBern 8192 d ((1+cos t)/2)) ∧
    (∀ j ≤ 8192, (1:ℝ)/10^18 ≤ d j)

theorem zone_cert_angle {B : ℝ → ℝ} (h : ZoneCertificate B) (t : ℝ) :
    0 < B (3*cos t) := by
  obtain ⟨a,v,d,hfit,hnodes,hrep,hbern⟩ := h
  have hd (j : ℕ) (hj : j < 384) :
      |v j-zoneCosFit 384 a (zoneAngle 384 j)| ≤ 1/10^27+zoneTol := by
    let Q := B (3*cos (zoneAngle 384 j))
    apply le_trans (abs_sub_le _ Q _)
    rw [abs_sub_comm Q]
    exact add_le_add (hnodes j hj) (hfit _)
  have hx := zone_fit_error t hd
  rw [show 2*↑(384:ℕ)=(768:ℝ) by norm_num] at hx
  apply zone_err hx (hfit t)
  rw [hrep t]
  exact zone_bern (by linarith [neg_one_le_cos t]) (by linarith [cos_le_one t]) hbern

theorem zone_cert_pos {B : ℝ → ℝ} (h : ZoneCertificate B)
    {y : ℝ} (hy : y ∈ Icc (-3:ℝ) 3) : 0 < B y := by
  have ht := zone_cert_angle h (arccos (y/3))
  rwa [cos_arccos (by linarith [hy.1]) (by linarith [hy.2]),show 3*(y/3)=y by ring] at ht

end Selection
