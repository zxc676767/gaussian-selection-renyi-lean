import Run18PeakSeparateResult
import Run18PeakPinBase

/-! Choose a split maximizing law and both leading indices simultaneously, on an arbitrary approaching path. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {c : ℕ}

theorem peaksingle18_choose (hc : 1 ≤ c) (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hf : Tendsto (fun k => centerlaw18M (b k) (f k)) F (𝓝 m))
    (hs : ∀ᶠ k in F, peakpin18Split c (b k) (f k)) :
    ∃ (P : ι → Fin (c+1+1) → ℝ) (I J : ι → Fin (c+1+1)),
      ∀ᶠ k in F, peaksep18Data (P k) (b k) (f k) (I k) (J k) := by
  let B (k : ι) (z : (Fin (c+1+1) → ℝ) × Fin (c+1+1) × Fin (c+1+1)) :=
    peaksep18Data z.1 (b k) (f k) z.2.1 z.2.2
  let Z k := Classical.epsilon (B k)
  refine ⟨fun k => (Z k).1,fun k => (Z k).2.1,fun k => (Z k).2.2,?_⟩
  filter_upwards [hs,centerlaw18_domain hp hb hf] with k h H
  obtain ⟨p,ho,ht⟩ := h
  obtain ⟨i,j,hj⟩ := bandtest18_choose (by omega) ho.1 H.1 ho.2.1 H.2.1
  exact Classical.epsilon_spec (show ∃ z, B k z from ⟨(p,i,j),ho,ht,hj⟩)

end Selection
