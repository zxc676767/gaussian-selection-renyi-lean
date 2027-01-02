import Run18RateShapeBase

/-! A bounded nonnegative vector admits a limit along each ultrafilter below the original filter. This permits arbitrary variation of the ordering and support. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem rateshape18_compact {Y : ι → Fin n → ℝ}
    (hy : ∀ᶠ i in F, ∀ k, 0 ≤ Y i k)
    (hs : Tendsto (fun i => ∑ k, Y i k) F (𝓝 m))
    (U : Ultrafilter ι) (hu : (U : Filter ι) ≤ F) :
    ∃ v, Tendsto Y U (𝓝 v) := by
  have hh : ∀ᶠ i in F, Y i ∈ Icc (0 : Fin n → ℝ) (fun _ => m+1) := by
    filter_upwards [hy,hs.eventually (gt_mem_nhds (lt_add_of_pos_right m zero_lt_one))]
      with i hi hl
    refine ⟨hi,fun k => ?_⟩
    exact le_trans (Finset.single_le_sum (f := Y i) (fun j _ => hi j) (Finset.mem_univ k))
      (le_of_lt hl)
  have ha : Icc (0 : Fin n → ℝ) (fun _ => m+1) ∈ Ultrafilter.map Y U :=
    Ultrafilter.mem_map.mpr (hu hh)
  obtain ⟨v,_,ht⟩ := isCompact_Icc.ultrafilter_le_nhds' (Ultrafilter.map Y U) ha
  rw [Ultrafilter.coe_map] at ht
  exact ⟨v,ht⟩

end Selection
