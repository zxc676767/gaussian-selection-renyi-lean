import Run18PeakSingleOrder

/-! Once a split maximizer occurs, all larger entropies through log two have only split maximizers. The lower side of any equal-tail winner has exactly one law for each leading label. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {c : ℕ}

theorem peaksingle18_result (hc : 1 < c) :
    ∃ δ > (0:ℝ), ∀ u ∈ Ioo 0 δ, peaksingle18Order c u ∧
      {h ∈ Ioc 0 (log 2) | peakpin18Flat c u h ∧ peakpin18Split c u h}.Subsingleton ∧
      ∀ x y : ℝ, 0 < x → x < y → y ≤ log 2 →
        (peakpin18Split c u x → ordsplit18All c u y) ∧
        (peakpin18Flat c u y → Peak18Exact (c+1+1) (1+u) x) := by
  obtain ⟨δ,hp,hf⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (peaksingle18_order hc)
  refine ⟨δ,hp,fun u hu => ⟨hf hu,peaksingle18_ties (hf hu),?_⟩⟩
  intro x y hx hxy hy
  have ha := lt_add_of_pos_right (1:ℝ) hu.1
  have he := hf hu x y hx hxy hy
  constructor
  · intro hs p ho
    exact (ordmax18_options hc.le ha ⟨hx.trans hxy,hy⟩ ho).resolve_left
      fun h => he hs ⟨p,ho,h⟩
  intro hs
  refine ordflat18_exact (by omega) ha ⟨hx,hxy.trans_le hy⟩ ?_
  intro p ho
  exact (ordmax18_options hc.le ha ⟨hx,(hxy.trans_le hy).le⟩ ho).resolve_right
    fun h => he ⟨p,ho,h⟩ hs

end Selection
