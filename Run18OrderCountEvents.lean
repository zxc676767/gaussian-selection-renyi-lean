import Run18TraceIntervalTie
import Run18TraceStairResult

/-! Count events using actual minimizing laws with unequal support cardinalities. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def ordcount18Events (n : ℕ) (u : ℝ) :=
  {h ∈ Ioo 0 (log ↑(n+1 : ℕ)) | trint18Tie n u h}

theorem ordcount18_set {H : Fin (n-1) → ℝ} (hs : StrictMono H)
    (hi : ∀ i, H i ∈ Ioo 0 (log ↑(n+1 : ℕ)))
    (hp : ∀ h ∈ Ioo 0 (log ↑(n+1 : ℕ)), trstair18Profile n u h H) :
    ordcount18Events n u = range H := by
  ext h
  constructor
  · rintro ⟨hh,ht⟩
    obtain ⟨i,he⟩ := (trstair18_iff hs h).mp ((trint18_tie (hp h hh).1).mp ht)
    exact ⟨i,he.symm⟩
  rintro ⟨i,rfl⟩
  exact ⟨hi i,(trint18_tie (hp _ (hi i)).1).mpr
    ((trstair18_iff hs _).mpr ⟨i,rfl⟩)⟩

theorem ordcount18_count {H : Fin (n-1) → ℝ} (hs : StrictMono H)
    (ht : ordcount18Events n u = range H) :
    (ordcount18Events n u).ncard = n-1 := by
  rw [ht,←image_univ,ncard_image_of_injective _ hs.injective,ncard_univ,
    Nat.card_eq_fintype_card,Fintype.card_fin]

end Selection
