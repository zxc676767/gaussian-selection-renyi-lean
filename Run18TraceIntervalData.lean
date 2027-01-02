import Run18TraceIntervalSafe
import Run18TraceIntervalSet
import Run18TraceStairUniform

/-! Choose a tolerance that also prevents a transition from entering or leaving the interval through either endpoint. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def trint18Data (n : ℕ) (u x y ε : ℝ) (H : Fin (n-1) → ℝ) : Prop :=
  trstair18Cuts n ε u (Icc x y) H ∧
  (∀ h, centerlaw18M u h ∈ Icc x y → trstair18Profile n u h H) ∧
  ∀ i, (centerlaw18M u (H i) ∈ Icc x y ↔ i ∈ trint18List n x y) ∧
    (i ∈ trint18List n x y → centerlaw18M u (H i) ∈ Ioo x y)

theorem trint18_data (n : ℕ) [NeZero n] (hx : 0 < x) (ha : tailflat18Off n x)
    (hb : tailflat18Off n y) (he : 0 < ε) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∃ H, trint18Data n u x y ε H := by
  obtain ⟨e,hv,ht⟩ := trint18_safe ha hb he
  have hk : ∀ m ∈ Icc x y, 0 < m := fun _ h => hx.trans_le h.1
  filter_upwards [trstair18_uniform n hv.1 isCompact_Icc hk] with u hu
  obtain ⟨H,⟨hm,hw,hs⟩,hp⟩ := hu
  refine ⟨H,⟨hm,?_,hs⟩,hp,?_⟩
  · intro i
    obtain ⟨h1,h2,h3,h4⟩ := hw i
    exact ⟨h1,h2,h3.trans hv.2,h4⟩
  intro i
  exact trint18_match (ht i).1 (ht i).2 (hw i).2.2.1

end Selection
