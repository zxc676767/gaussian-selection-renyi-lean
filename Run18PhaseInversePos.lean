import Run18PhaseRemoveLimit
import Run18PhaseLimitTheta

/-! On the explicit initial interval, the reciprocal logarithmic derivative Z is analytic and lies between zero and three times its argument. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F G W g : ℝ → ℝ} {a b x z : ℝ} {upper : Bool}
open MeasureTheory

theorem phaseinverse18_pos (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) (hh : h ≤ log ↑(k+l : ℕ))
    (hu : u ∈ Ioo 0 (phaselow18Cut α (k+l+m))) :
    let F := phasechart18F k l m α h
    0 < F u ∧ 0 < deriv F u ∧ AnalyticAt ℝ (phaseremove18Z F) u ∧
      0 < phaseremove18Z F u ∧ phaseremove18Z F u ≤ 3*u := by
  intro F
  have ht : u < 1/8 := (lt_min_iff.mp hu.2).1
  have hf : AnalyticAt ℝ F u := phasechart18_interior ha hk hl hm lo hi u
    ⟨hu.1,by linarith only [ht]⟩
  obtain ⟨hp,hs⟩ := phaseslope18_result ha hk hl hm lo hi hh
    (G:=F) (fun _ _ => rfl) hu
  have hz : 0 < 3*u := mul_pos (by norm_num) hu.1
  have hg : 0 < deriv F u := by
    have h := (one_div_pos.mpr hz).trans_le hs
    exact by simpa only [zero_mul] using (lt_div_iff₀ hp).mp h
  refine ⟨hp,hg,hf.div (phaselog18_deriv hf) hg.ne',div_pos hp hg,?_⟩
  rw [phaseremove18Z,div_le_iff₀ hg]
  have he := (div_le_div_iff₀ hz hp).mp hs
  simpa only [one_mul,mul_comm (deriv F u)] using he

end Selection
