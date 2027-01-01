import Tube15Data
import Tube15Cone
import Node12List

noncomputable section
open Set MeasureTheory
namespace Selection

theorem cone15_row {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {t : ℝ} {p u e f g D : ℂ} {X : Ω → ℝ} {m : ℕ}
    (hm : Measurable X) (hs : Integrable (fun s => (X s)^2) μ)
    (hp : 0 < ∫ _ : Ω, (1:ℝ) ∂μ)
    (hu : (∫ _ : Ω, (1:ℝ) ∂μ) ≤ 2)
    (hv : (∫ s, (X s)^2 ∂μ) ≤ 1.15^2 * ∫ _ : Ω, (1:ℝ) ∂μ)
    (hn : ‖p‖ = ‖∫ s, cone15Phase X s ∂μ‖)
    (ho : 4 ≤ m) (he : u^m = p)
    (he' : ‖e‖ ≤ 1) (hg : ‖g‖ ≤ 1)
    (hadj : ‖e‖+‖f‖ ≤ 10 * ∫ _ : Ω, (1:ℝ) ∂μ)
    (hd : p*D = (t:ℂ)*(e*f+f*g+g*e)*u) :
    Data15Row t u g D := by
  refine ⟨p,e,f,_,m,ho,he,?_,?_,he',hg,hadj,hd⟩
  · rw [hn]
    exact cone15_norm.trans hu
  · rw [hn]
    exact (cone15_strict hm hs hp hv).1

def Tube15Input : Prop := ∀ d, ∃ a, Data15 (node12Order d) a

variable {n : ℕ} [NeZero n] {p : Fin n → ℝ} {α h : ℝ}

theorem tube15_minimum (hf : Tube15Input) (hc : Node12Rounding)
    (ha : 1 < α) (hp : Law p) (he : entropy α p = h)
    (hm : IsLocalMinOn gaussianWidth (full10Face α h p) p) :
    (positiveMasses p).card ≤ 2 :=
  node12_minimum (data15_extension hf) hc ha hp he hm

theorem tube15_support (hf : Tube15Input) (hc : Node12Rounding)
    (ha : 1 < α) {r : ℕ} :
    List12Best n α h r ↔
      ∃ p : Fin n → ℝ, Orbit11Opt false α h p ∧ (positiveSupport p).card = r :=
  node12_support (data15_extension hf) hc ha

end Selection
