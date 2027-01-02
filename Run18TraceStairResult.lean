import Run18TraceStairUniform
import Run18TraceStairOrder

/-! Exact distribution sets, multiplicities, tie locations and support order in the lower transition regime. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem trstair18_result (n : ℕ) [NeZero n] (he : 0 < ε) {K : Set ℝ}
    (hK : IsCompact K) (hk : ∀ m ∈ K, 0 < m) :
    ∃ δ > (0:ℝ), ∀ u ∈ Ioo 0 δ, ∃ H : Fin (n-1) → ℝ,
      trstair18Cuts n ε u K H ∧
      (∀ h, centerlaw18M u h ∈ K → trstair18Profile n u h H) ∧
      (∀ h, (trrank18Rows H h).1 ≠ (trrank18Rows H h).2 ↔ ∃ i, h = H i) ∧
      (∀ x y, x < y → (trrank18Rows H x).2 ≤ (trrank18Rows H y).1) ∧
      ∀ i, trrank18Rows H (H i) = (i.val+1,i.val+1+1) := by
  obtain ⟨δ,hd,ht⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (trstair18_uniform n he hK hk)
  refine ⟨δ,hd,?_⟩
  intro u hu
  obtain ⟨H,hw,hp⟩ := ht hu
  exact ⟨H,hw,hp,trstair18_iff hw.1,fun _ _ h => trstair18_order H h,trrank18_tie hw.1⟩

end Selection
