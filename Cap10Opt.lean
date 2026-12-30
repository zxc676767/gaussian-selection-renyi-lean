import Cap10Tilt
import Cap10Closed

noncomputable section
open Set Real MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace Selection

theorem cap10_win {x : ℝ} {p f : ℝ → ℝ} (h : Cap10Law x p)
    (hl : ∀ t, (∃ u < t, 0 < p u) → log (p t) = f (osc9Z x t))
    (hm : ∀ r, Cap10Law x r → cap10D x r ≤ cap10D x p) :
    Mix9Win (osc9Measure x p) x (mix9Domain x p) f (cap10M x p)
      (cap10Int x p millsQ) (cap10Int x p wr9R) := by
  intro W hg hw hc ht hu
  letI := h.prob
  let A := ∫ t, W (osc9Z x t) ∂osc9Measure x p
  let q := cap10Tilt x p W A
  have ha : 0 < A := cap10_weight_pos h hg hw
  obtain ⟨hq,hn,hb⟩ := cap10_tilt_shape h hl ha hw hc ht
  have he (g : ℝ → ℝ) : cap10Int x q g = mix9Moment (osc9Measure x p) x W g :=
    cap10_weight_integral h W g A
  have hv : (∫ t, osc9Density x q t) = 1 := by
    have hi := he (fun _ => 1)
    simp only [cap10Int,mix9Moment,mul_one,one_mul] at hi
    exact hi.trans (div_self ha.ne')
  rw [← he] at hu
  rw [← he,← he,← he]
  exact hm q ⟨h.offset,hq,hn,hb,hv,hu⟩

def Cap10Power (x : ℝ) (p : ℝ → ℝ) : Prop :=
  ∃ C k : ℝ, 0 < C ∧ 1 ≤ k ∧
    ∀ᵐ t : ℝ, osc9Density x p t = {t | cap10Free p t}.indicator
      (fun v => C*gaussianOmega v*gaussianPhi (v-x)^k) t

theorem cap10_power {x : ℝ} {p : ℝ → ℝ} (h : Cap10Law x p)
    (hm : ∀ r, Cap10Law x r → cap10D x r ≤ cap10D x p) : Cap10Power x p := by
  letI := h.prob
  obtain ⟨f,hl,hf⟩ := cap10_shape h.bend
  exact act9_power h.offset h.mono h.bdd h.nn (cap10_convert x h.mono h.nn millsL)
    (cap10_convert x h.mono h.nn millsQ) (cap10_convert x h.mono h.nn wr9R)
    h.cap hl hf (cap10_win h hl hm)

end Selection
