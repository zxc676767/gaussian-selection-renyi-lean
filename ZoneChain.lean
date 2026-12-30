import Mathlib.Data.Real.Basic

/-! The 15 finite supporting cuts after the initial line.
Each pair is (supporting cutoff, right endpoint cutoff). -/
noncomputable section
namespace Selection

def zonePanels : List (ℝ × ℝ) :=
  [(-1.25,-1.125),(-1,-0.675),(-0.375,-0.2),(0,0.075),(0.15,0.19),
    (0.225,0.24),(0.26,0.28),(0.30,0.35),(0.40,0.50),(0.625,0.8),
    (1,1.25),(1.5,1.75),(2,2.25),(2.5,2.75),(3,3.50)]

def zoneChecks (V : ℝ → ℝ → ℝ) (T : ℝ → ℝ) (a : ℝ) : List (ℝ × ℝ) → Prop
  | [] => 0 < T a
  | (u,b)::rest => 0 < V u a ∧ 0 < V u b ∧ zoneChecks V T b rest

/-- Every endpoint appears with the appropriate supporting line.
The first left endpoint is zero and needs no scalar test. -/
def zone32 (I : ℝ → ℝ) (V : ℝ → ℝ → ℝ) (T : ℝ → ℝ) : Prop :=
  0 < I (-1.625) ∧ zoneChecks V T (-1.625) zonePanels

theorem zoneChecks_use {Z : Prop} {V : ℝ → ℝ → ℝ} {T w : ℝ → ℝ} {m : ℝ}
    (hl : ∀ u a b, 0 < V u a → 0 < V u b → w a < m → m ≤ w b → Z)
    (ht : ∀ a, 0 < T a → w a < m → Z)
    (xs : List (ℝ × ℝ)) (a : ℝ) (hv : zoneChecks V T a xs) (ha : w a < m) : Z := by
  induction xs generalizing a with
  | nil => exact ht a hv ha
  | cons pair xs ih =>
    rcases pair with ⟨u,b⟩
    rw [zoneChecks] at hv
    rcases le_or_gt m (w b) with h|h
    · exact hl u a b hv.1 hv.2.1 ha h
    exact ih b hv.2.2 h

theorem zone32_use {Z : Prop} {I : ℝ → ℝ} {V : ℝ → ℝ → ℝ} {T w : ℝ → ℝ} {m : ℝ}
    (h : zone32 I V T)
    (hi : ∀ b, 0 < I b → m ≤ w b → Z)
    (hl : ∀ u a b, 0 < V u a → 0 < V u b → w a < m → m ≤ w b → Z)
    (ht : ∀ a, 0 < T a → w a < m → Z) : Z := by
  rcases le_or_gt m (w (-1.625)) with hu|hu
  · exact hi _ h.1 hu
  exact zoneChecks_use hl ht zonePanels _ h.2 hu

end Selection
