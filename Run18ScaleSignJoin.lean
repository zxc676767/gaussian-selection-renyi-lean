import Run18ScaleSignCells

/-! An auxiliary map fixing both endpoints and the crossing preserves the signed location formula. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {E B : ℝ → ℝ} {a b x : ℝ}

theorem scalesign18_join (hx : x ∈ Ioo (0:ℝ) 1)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 B t)
    (h₀ : B 0 = 0) (h₁ : B 1 = 1) (hc : B x = x)
    (hl : ∀ t ∈ Ioo 0 x, E t < 0) (hr : ∀ t ∈ Ioo x 1, 0 < E t) :
    rootmass18On (scalesign18K E B) 0 1 (1 - 2*x) := by
  have ha := scalesign18_left (B := B) hx.1 (fun t ht => hb t ⟨ht.1,ht.2.trans hx.2.le⟩) hl
  have hd := scalesign18_right (B := B) hx.2 (fun t ht => hb t ⟨hx.1.le.trans ht.1,ht.2⟩) hr
  rw [hc,h₀] at ha
  rw [hc,h₁] at hd
  convert rootmass18_add ha hd using 1
  ring

end Selection
