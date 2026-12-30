import RingCos
import RingRect

/-! One sufficient analytic hypothesis on a closed rectangle for either degree. -/
noncomputable section
open Complex Metric Set
namespace Selection

def RingExtension (a b R A : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ H : ℂ → ℂ, (∀ x, ringRect a b R x → DifferentiableAt ℂ H x ∧ ‖H x‖ ≤ A) ∧
    ∀ t ∈ Icc a b, (H t).re = f t

variable {a b R A : ℝ} {f : ℝ → ℝ}

theorem ring_param (a b t : ℝ) :
    ringMap a b (ringTrace t) = (((a+b)/2 + (b-a)/2*Real.cos t : ℝ):ℂ) := by
  have hh := ring_cos 1 t
  simp only [pow_one,Nat.cast_one,one_mul] at hh
  rw [ringMap,hh]
  push_cast
  ring

theorem ring_param_mem (hab : a ≤ b) (t : ℝ) :
    (a+b)/2 + (b-a)/2*Real.cos t ∈ Icc a b := by
  constructor <;> nlinarith [Real.neg_one_le_cos t,Real.cos_le_one t]

theorem RingExtension.pull (h : RingExtension a b R A f) (hab : a ≤ b) (hr : 1 < R) :
    ∃ F : ℂ → ℂ, RingAnalytic R A F ∧
      ∀ t, (F (ringTrace t)).re = f ((a+b)/2 + (b-a)/2*Real.cos t) := by
  obtain ⟨H,hd,he⟩ := h
  refine ⟨H ∘ ringMap a b,?_,?_⟩
  · have hk (z : ℂ) (hl : R⁻¹ ≤ ‖z‖) (hu : ‖z‖ ≤ R) :
        DifferentiableAt ℂ (H ∘ ringMap a b) z ∧ ‖H (ringMap a b z)‖ ≤ A := by
      have hz := norm_pos_iff.mp ((inv_pos.mpr (zero_lt_one.trans hr)).trans_le hl)
      have hg := hd _ (ring_map_rect hab hr hl hu)
      exact ⟨hg.1.comp z (ring_map_deriv a b hz),hg.2⟩
    refine ⟨hr,?_,?_,?_⟩
    · intro z hz
      simp only [mem_diff,mem_closedBall,mem_ball,dist_zero_right,not_lt] at hz
      exact (hk z hz.2 hz.1).1.continuousAt.continuousWithinAt
    · intro z hz
      simp only [mem_diff,mem_closedBall,mem_ball,dist_zero_right,not_le] at hz
      exact (hk z hz.2.le hz.1.le).1
    · intro z hz
      have hw := (ring_inv_lt hr).trans hr
      exact (hk z (by rcases hz with h1|h2 <;> linarith)
        (by rcases hz with h1|h2 <;> linarith)).2
  · intro t
    rw [Function.comp_apply,ring_param,he _ (ring_param_mem hab t)]

theorem RingExtension.zone {B : ℝ → ℝ} (h : RingExtension (-3) 3 (3/2) (10^40) B) :
    ZoneRing B := by
  obtain ⟨F,hf,hb⟩ := h.pull (by norm_num) (by norm_num)
  exact ⟨F,hf,fun t => (hb t).trans (by congr 1;ring)⟩

end Selection
