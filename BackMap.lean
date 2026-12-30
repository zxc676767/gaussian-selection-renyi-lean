import LongWindow
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! Inverting the log-gap in translated coordinates. At each value in
the image we use a genuine open interval inside the range, so the two
endpoint derivatives are ordinary derivatives. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {u : Fin n → ℝ}

def backMap (u c : Fin n → ℝ) (x t : ℝ) : ℝ :=
  Function.invFun (logGap (gaussianJ u c)) (t + logGap (gaussianJ u c) x)

theorem backMap_strict (hu : Law u) (c : Fin n → ℝ) :
    StrictMono (logGap (gaussianJ u c)) := by
  apply strictMono_of_deriv_pos
  intro z
  rw [(gaussianLogGap_deriv hu c z).deriv]
  exact gaussianM_pos hu c z

theorem backMap_at (hu : Law u) (c : Fin n → ℝ) (x t w : ℝ)
    (h : logGap (gaussianJ u c) w = t + logGap (gaussianJ u c) x) :
    backMap u c x t = w := by
  rw [backMap, ← h]
  exact Function.leftInverse_invFun (backMap_strict hu c).injective w

theorem backMap_deriv_at (hu : Law u) (c : Fin n → ℝ) (x t w : ℝ)
    (h : logGap (gaussianJ u c) w = t + logGap (gaussianJ u c) x) :
    HasDerivAt (backMap u c x) (1 / gaussianM u c (backMap u c x t)) t := by
  let F := logGap (gaussianJ u c)
  have hF : StrictMono F := backMap_strict hu c
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun z =>
    (gaussianLogGap_deriv hu c z).continuousAt
  have hw : backMap u c x t = w := backMap_at hu c x t w h
  change F w = t + F x at h
  have hI (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ z in 𝓝 t, F (w-ε) < z + F x ∧ z + F x < F (w+ε) := by
    have ht : Tendsto (fun z : ℝ => z + F x) (𝓝 t) (𝓝 (F w)) := by
      rw [h]
      exact tendsto_id.add_const _
    exact ht.eventually (Ioo_mem_nhds (hF (sub_lt_self w he)) (hF (lt_add_of_pos_right w he)))
  have hlocal : ∀ᶠ z in 𝓝 t, F (backMap u c x z) - F x = z := by
    filter_upwards [hI 1 one_pos] with z hz
    obtain ⟨r,_,hr⟩ := intermediate_value_Icc (show w-1 ≤ w+1 by linarith)
      hc.continuousOn (show z + F x ∈ Icc (F (w-1)) (F (w+1)) from ⟨hz.1.le,hz.2.le⟩)
    rw [backMap_at hu c x z r hr,hr,add_sub_cancel_right]
  have hct : ContinuousAt (backMap u c x) t := by
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε he
    filter_upwards [hlocal,hI ε he] with z hz hv
    have ha : w-ε < backMap u c x z := hF.lt_iff_lt.mp (by linarith only [hz,hv.1])
    have hb : backMap u c x z < w+ε := hF.lt_iff_lt.mp (by linarith only [hz,hv.2])
    rw [hw,Real.dist_eq,abs_lt]
    constructor <;> linarith
  rw [one_div]
  exact HasDerivAt.of_local_left_inverse hct
    ((gaussianLogGap_deriv hu c _).sub_const (F x)) (gaussianM_pos hu c _).ne' hlocal

theorem backMap_deriv (hu : Law u) (c : Fin n → ℝ) {x y p q : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hl : logGap (gaussianJ u c) x = p)
    (hr : logGap (gaussianJ u c) (x+y) - logGap (gaussianJ u c) x = q)
    (t : ℝ) (ht : t ∈ Icc (-p) q) :
    HasDerivAt (backMap u c x) (1 / gaussianM u c (backMap u c x t)) t := by
  have hc : Continuous (logGap (gaussianJ u c)) :=
    continuous_iff_continuousAt.mpr fun z => (gaussianLogGap_deriv hu c z).continuousAt
  have h0 := logGap_zero _ (gaussianJ_pos hu c 0)
  have hmem : t + logGap (gaussianJ u c) x ∈
      Icc (logGap (gaussianJ u c) 0) (logGap (gaussianJ u c) (x+y)) :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  obtain ⟨w,_,hw⟩ := intermediate_value_Icc (add_pos hx hy).le hc.continuousOn hmem
  exact backMap_deriv_at hu c x t w hw

end Selection
