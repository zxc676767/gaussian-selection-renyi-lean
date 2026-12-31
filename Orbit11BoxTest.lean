import Orbit11Box

noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {F : Orbit11Cube → ℝ}

theorem orbit11_box_trim (hc : ContinuousOn F (orbit11Box 0)) :
    0 < orbit11BoxTest F ↔
      ∃ δ ∈ Ioo (0:ℝ) 1, ¬0 < orbit11BoxGap F δ := by
  apply orbit11_length_down
  intro x hx y hy hxy hg
  refine (orbit11_box_gap hc hx.1).mpr (fun t ht => ?_)
  obtain ⟨u,hu,he⟩ := (orbit11_box_gap hc hy.1).mp hg t ht
  exact ⟨u,orbit11_box_mono hxy hu,he⟩

/-- The two outer scalar integrals make a single zero detectable even
when it lies in a set of volume zero in the parameter cube. -/
theorem orbit11_box_test (hc : ContinuousOn F (orbit11Box 0)) :
    0 < orbit11BoxTest F ↔ ∃ x ∈ orbit11Box 0, F x ≤ 0 := by
  rw [orbit11_box_trim hc]
  constructor
  · rintro ⟨δ,hδ,hg⟩
    have hs := orbit11_closed_sub hδ.1
    have hne : (orbit11ClosedBox δ).Nonempty := by
      obtain ⟨u,hu,_⟩ := (orbit11_box_gap hc hδ.1).mp hg (1/2) (by norm_num)
      exact ⟨u,orbit11_box_sub δ hu⟩
    obtain ⟨x,hx,hm⟩ := (orbit11_box_compact δ).exists_isMinOn hne (hc.mono hs)
    refine ⟨x,hs hx,le_of_not_gt ?_⟩
    intro hn
    have ht : min (F x) (1/2) ∈ Ioo (0:ℝ) 1 :=
      ⟨lt_min hn (by norm_num),(min_le_right _ _).trans_lt (by norm_num)⟩
    obtain ⟨u,hu,he⟩ := (orbit11_box_gap hc hδ.1).mp hg _ ht
    exact (he.trans_le (min_le_left _ _)).not_le
      (isMinOn_iff.mp hm u (orbit11_box_sub δ hu))
  rintro ⟨x,hx,he⟩
  obtain ⟨δ,hδ,hu⟩ := orbit11_box_interior hx
  exact ⟨δ,hδ,(orbit11_box_gap hc hδ.1).mpr (fun t ht => ⟨x,hu,he.trans_lt ht.1⟩)⟩

end Selection
