import StripConvolution
import StripFactor
import ZoneQEnvelope
import ZoneMarks

/-! The truncated moments in the outer ellipse, including the row for the
whole real line. All quantifiers range over the actual scalar functions. -/
noncomputable section
open Set MeasureTheory
namespace Selection

variable {G r f : ℝ → ℝ} {F : ℂ → ℂ}

theorem StripFactor.moment (h : StripFactor f F) (hr : MomentZoneRate r) (s : Set ℝ) :
    ZoneHol (fun y => ∫ t in s, momentZoneG r t * f (t-y)) (10^6) := by
  refine stripConv_hol (momentZoneG_continuous hr) h.real h.diff ?_
    (zoneQEnvelope_int hr) (fun t => (zoneQEnvelope_pos r t).le) (zoneQEnvelope_bound hr) s
  intro t w hw
  have hp := momentZoneG_pos r t
  rw [stripConv,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_left (h.bound t w hw) hp.le).trans_eq (by unfold zoneQEnvelope;ring)

theorem zoneEndHol_true (hr : MomentZoneRate r) (b : ℝ) : ZoneEndHol (momentZoneG r) b :=
  ⟨strip_f_factor.moment hr (Ioi b),strip_m_factor.moment hr (Ioi b)⟩

def stripCut : Option ℝ → Set ℝ
  | none => univ
  | some a => Ioi a

theorem stripCut_eq (a : Option ℝ) (y : ℝ) :
    momentZoneCut (zoneCutU a y) y = stripCut a := by
  cases a with
  | none => exact momentZoneCut_zero y
  | some a => exact momentZoneCut_mills a y

theorem zoneOuter_true (hr : MomentZoneRate r) {j : ZoneJob} (hj : j ∈ zoneJobs) :
    ZoneOuter (momentZoneG r) j := by
  have hm := zone_marked_all j hj
  cases j with
  | tail b => exact zoneEndHol_true hr b
  | line a b =>
    rw [zoneMarked] at hm
    have hu := strip_cut_hol hm.1
    rw [ZoneOuter]
    simp only [zoneQF,zoneQM,zoneQQ,stripCut_eq]
    exact ⟨strip_f_factor.moment hr (stripCut a),strip_m_factor.moment hr (stripCut a),
      strip_q_factor.moment hr (stripCut a),hu.1,hu.2,zoneEndHol_true hr b⟩

theorem zoneRing_true (hr : MomentZoneRate r) {j : ZoneJob} (hj : j ∈ zoneJobs) :
    ZoneRing (zoneTruth (momentZoneG r) j) :=
  zone_outer_ring (momentZoneG_kernel hr) (zoneOuter_true hr hj)

theorem zone_approximation_true (hr : MomentZoneRate r) {j : ZoneJob} (hj : j ∈ zoneJobs) :
    ∃ a : ℕ → ℝ, ∀ t, |zoneCosFit 384 a t -
      zoneTruth (momentZoneG r) j (3*Real.cos t)| ≤ zoneTol :=
  (zoneRing_true hr hj).fit

end Selection
