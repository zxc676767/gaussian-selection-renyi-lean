import Run18TraceIntervalTie
import Run18TraceIntervalMatch
import Run18TraceStairOrder
import Run18TraceStairProfile

/-! The true tie entropies are the image of the limiting indices under the ordered list of transition entropies. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def trint18Events (n : ℕ) (u x y : ℝ) :=
  {h | centerlaw18M u h ∈ Icc x y ∧ trint18Tie n u h}

def trint18List (n : ℕ) (x y : ℝ) :=
  {i : Fin (n-1) | rung18Next (i.val+1) ∈ Ioo x y}

theorem trint18_set {H : Fin (n-1) → ℝ} (hm : StrictMono H)
    (ht : ∀ i, centerlaw18M u (H i) ∈ Icc x y ↔ i ∈ trint18List n x y)
    (hp : ∀ h, centerlaw18M u h ∈ Icc x y → trstair18Profile n u h H) :
    trint18Events n u x y = H '' trint18List n x y := by
  ext h
  constructor
  · rintro ⟨hh,he⟩
    obtain ⟨i,rfl⟩ := (trstair18_iff hm h).mp ((trint18_tie (hp h hh).1).mp he)
    exact ⟨i,(ht i).mp hh,rfl⟩
  rintro ⟨i,hi,rfl⟩
  have hv := (ht i).mpr hi
  exact ⟨hv,(trint18_tie (hp _ hv).1).mpr ((trstair18_iff hm _).mpr ⟨i,rfl⟩)⟩

end Selection
