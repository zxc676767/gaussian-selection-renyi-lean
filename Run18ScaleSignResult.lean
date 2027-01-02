import Run18ScaleSignJoin
import Run18ScaleSignCorrection

/-! The corrected signed integral locates a simple crossing of a smooth compactified residual with flat endpoints. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {E B : ℝ → ℝ} {a b x : ℝ}

open MeasureTheory

def scalesign18T (E : ℝ → ℝ) :=
  (1/2 : ℝ) * (1 - ∫ t in (0:ℝ)..1, scalesign18K E (scalesign18B E) t)

theorem scalesign18_result (hx : x ∈ Ioo (0:ℝ) 1)
    (hs : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 E t ∧ ContDiffAt ℝ 1 (deriv E) t)
    (h₀ : deriv E 0 = 0) (h₁ : deriv E 1 = 0)
    (hz : E x = 0) (hn : deriv E x ≠ 0) (hm : StrictMonoOn E (Icc 0 1)) :
    IntervalIntegrable (scalesign18K E (scalesign18B E)) volume 0 1 ∧
      scalesign18T E = x ∧ HasDerivAt (scalesign18B E) 0 x := by
  have ht : x ∈ Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2.le⟩
  have hb : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 (scalesign18B E) t := by
    intro t h
    apply scalesign18_smooth (hs t h).1 (hs t h).2
    intro he
    have e := hm.injOn h ht (he.trans hz.symm)
    rwa [e]
  have hl : ∀ t ∈ Ioo 0 x, E t < 0 := fun t h =>
    (hm ⟨h.1.le,(h.2.trans hx.2).le⟩ ht h.2).trans_eq hz
  have hr : ∀ t ∈ Ioo x 1, 0 < E t := fun t h =>
    hz.symm.trans_lt (hm ht ⟨(hx.1.trans h.1).le,h.2.le⟩ h.1)
  obtain ⟨hi,he⟩ := scalesign18_join hx hb (scalesign18_fixed (.inr h₀))
    (scalesign18_fixed (.inr h₁)) (scalesign18_fixed (.inl hz)) hl hr
  refine ⟨hi,?_,scalesign18_flat ((hs x ht).1.differentiableAt le_rfl)
    ((hs x ht).2.differentiableAt le_rfl) hz hn⟩
  rw [scalesign18T,he]
  ring

end Selection
