import Run18TailEnvelopeSelect
import Run18TailEnvelopeHalf

/-! Extend the bound past the center on the left by any moving
nonnegative width of smaller order than the center itself. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y : ℝ}


variable {r : ι → ℝ}

theorem tailenv18_band (hb : Tendsto b F (𝓝[>] 0)) (hp : ∀ i, 0 ≤ r i)
    (hr : Tendsto (fun i => r i/centerlaw18K (b i)) F (𝓝 0)) :
    ∀ᶠ i in F, ∀ t ∈ Icc (centerlaw18K (b i)-r i) (centerlaw18K (b i)),
      |tailtay18B (b i) t| ≤ (horizon18Z+2)/2 := by
  refine tailenv18_select
    (s:=fun i => Icc (centerlaw18K (b i)-r i) (centerlaw18K (b i)))
    (p:=fun i t => |tailtay18B (b i) t| ≤ (horizon18Z+2)/2)
    (fun i => ⟨centerlaw18K (b i),sub_le_self _ (hp i),le_rfl⟩) ?_
  intro g hg
  have hl := ((centererr18_limit hb (t:=g) (tailenv18_ratio hb hr hg)).div_const 2).abs
  have hc : |(horizon18Z-1/2)/2| < (horizon18Z+2)/2 := by
    rw [abs_lt]
    constructor <;> linarith only [centerlaw18_z]
  exact (hl.eventually (gt_mem_nhds hc)).mono fun _ hi => le_of_lt hi

theorem tailenv18_global (hb : Tendsto b F (𝓝[>] 0)) (hp : ∀ i, 0 ≤ r i)
    (hr : Tendsto (fun i => r i/centerlaw18K (b i)) F (𝓝 0)) :
    ∀ᶠ i in F, ∀ t ≥ centerlaw18K (b i)-r i,
      |tailtay18B (b i) t| ≤ (horizon18Z+2)/2 := by
  filter_upwards [tailenv18_band hb hp hr,tailenv18_half hb] with i hi hh
  intro t ht
  rcases le_total t (centerlaw18K (b i)) with h|h
  · exact hi t ⟨ht,h⟩
  exact hh t h

end Selection
