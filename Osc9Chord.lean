import Osc9Valley
import MillsConvex
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
open Real Set
namespace Selection

def osc9Z (x t : ℝ) := Real.log (gaussianPhi (t-x))
theorem osc9_zdiff (x u : ℝ) : HasDerivAt (osc9Z x) (gaussianOmega (u-x)) u := by
  have hd := ((gaussianPhi_deriv (u-x)).log (gaussianPhi_pos _).ne').comp u
    ((hasDerivAt_id' u).sub_const x)
  rw [mul_one] at hd
  exact hd

theorem osc9_zmono (x : ℝ) : StrictMono (osc9Z x) :=
  strictMono_of_deriv_pos fun u => by rw [(osc9_zdiff x u).deriv];exact gaussianOmega_pos _

theorem osc9_chord (x : ℝ) {a b : ℝ} (hab : a < b) :
    ∃ k c : ℝ, let f := fun u => gaussianOmega (u-x)-k*osc9Z x u-c
               (∀ u ∈ Ioo a b, 0 < f u) ∧ (∀ u ∉ Ioo a b, f u ≤ 0) := by
  let k := (gaussianOmega (b-x)-gaussianOmega (a-x))/(osc9Z x b-osc9Z x a)
  let c := gaussianOmega (a-x)-k*osc9Z x a
  let f := fun u => gaussianOmega (u-x)-k*osc9Z x u-c
  refine ⟨k,c,?_⟩
  have ha : f a = 0 := sub_self _
  have hb : f b = 0 := by
    have he : k*(osc9Z x b-osc9Z x a) = gaussianOmega (b-x)-gaussianOmega (a-x) :=
      div_mul_cancel₀ _ (sub_pos.mpr (osc9_zmono x hab)).ne'
    unfold f c
    linarith only [he]
  have hd (u : ℝ) : HasDerivAt f ((-millsL (u-x)-k)*gaussianOmega (u-x)) u := by
    have h := (gaussianOmega_deriv (u-x)).comp u ((hasDerivAt_id' u).sub_const x)
    rw [mul_one] at h
    rw [sub_mul]
    exact (h.sub ((osc9_zdiff x u).const_mul k)).sub_const c
  have df : Differentiable ℝ f := fun u => (hd u).differentiableAt
  obtain ⟨r,hr,hr'⟩ := exists_deriv_eq_slope f hab df.continuous.continuousOn df.differentiableOn
  rw [(hd r).deriv,hb,ha,sub_self,zero_div] at hr'
  have hk := (mul_eq_zero.mp hr').resolve_right (gaussianOmega_pos _).ne'
  have h₁ : StrictMonoOn f (Iic r) := by
    intro u hu v hv huv
    obtain ⟨s,hs,hs'⟩ := exists_deriv_eq_slope f huv df.continuous.continuousOn df.differentiableOn
    rw [(hd s).deriv,eq_div_iff (sub_pos.mpr huv).ne'] at hs'
    have hp := millsL_strict (sub_lt_sub_right (hs.2.trans_le (mem_Iic.mp hv)) x)
    apply sub_pos.mp
    rw [← hs']
    exact mul_pos (mul_pos (by linarith only [hk,hp]) (gaussianOmega_pos _)) (sub_pos.mpr huv)
  have h₂ : StrictAntiOn f (Ici r) := by
    intro u hu v hv huv
    obtain ⟨s,hs,hs'⟩ := exists_deriv_eq_slope f huv df.continuous.continuousOn df.differentiableOn
    rw [(hd s).deriv,eq_div_iff (sub_pos.mpr huv).ne'] at hs'
    have hp := millsL_strict (sub_lt_sub_right ((mem_Ici.mp hu).trans_lt hs.1) x)
    apply sub_neg.mp
    rw [← hs']
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith only [hk,hp])
      (gaussianOmega_pos _)) (sub_pos.mpr huv)
  constructor
  · intro u hu
    rcases le_total u r with h|h
    · exact ha.symm.trans_lt (h₁ hr.1.le h hu.1)
    exact hb.symm.trans_lt (h₂ h hr.2.le hu.2)
  intro u hu
  rcases le_or_gt u a with h|h
  · exact (h₁.monotoneOn (h.trans hr.1.le) hr.1.le h).trans_eq ha
  have h' : b ≤ u := le_of_not_gt fun e => hu ⟨h,e⟩
  exact (h₂.antitoneOn hr.2.le (hr.2.le.trans h') h').trans_eq hb

end Selection
