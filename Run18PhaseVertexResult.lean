import Run18PhaseVertexConverge

/-! The missing endpoint width is the actual value of the two-level vertex below the anchor or of the uniform vertex at the anchor. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b c v e K L M β H : ℝ}
variable {F G : ℝ → ℝ} {w : ℝ}
variable {upper : Bool}
open MeasureTheory
variable {r : ℕ}

theorem phasevertex18_result (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) (hh : h ≤ log ↑(k+l : ℕ)) :
    Tendsto (orbit11Track k l m α h) (𝓝[>] 0) (𝓝 (phasevertex18W k l α h)) := by
  letI : NeZero (k+l+m) := ⟨by omega⟩
  have hn := le_refl (k+l+m)
  obtain ⟨hp,_,he⟩ := phasevertex18_law ha hk hl lo hh hn
  have hc := phasevertex18_converge ha hk hl hm lo hi hh hn
  have ht : Tendsto (fun u => orbit11Law α h u hn) (𝓝[>] 0)
      (𝓝[{p | Law p}] (phasevertex18Law α h hn)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hc,?_⟩
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
    have S : Orbit11Shape k l m u := ⟨hk,hm,hu.1,hu.2⟩
    exact (orbit11_arc_feasible S ha lo hi hn).1
  rw [← he]
  apply (((gaussianWidth_continuous _ _ hp).tendsto).comp ht).congr'
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
  have S : Orbit11Shape k l m u := ⟨hk,hm,hu.1,hu.2⟩
  rw [orbit11Track,if_neg hm.ne',orbit11_direct_eq S ha lo hi]
  exact (orbit11_arc_feasible S ha lo hi hn).2.2

end Selection
