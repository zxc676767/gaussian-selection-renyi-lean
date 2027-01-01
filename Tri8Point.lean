import Tri8Bridge
import Mathlib.Analysis.SpecificLimits.Normed

/-! A strict pointwise test by shrinking polynomial intervals. -/
noncomputable section
open Real Set Filter Topology
namespace Selection

theorem tri8_mass_pos (a b : ℝ) : 0 < tri8Mass a b := by
  let v := tri8Prices a (b-a)
  have h := tri8_mass tri8_card (tri8_pos 0) (tri8_pos 1) (tri8_pos 2)
    (by decide) (by decide) (by decide) v
  have hx : v 0-v 1 = a := (tri8_labels a (b-a)).1
  have hy : v 0-v 2 = b := by
    have he : v 1-v 2 = b-a := (tri8_labels a (b-a)).2
    linarith only [hx,he]
  rw [hx,hy] at h
  exact (gaussianJ_pos triadLaw_prob v (v 0)).trans_eq h

def Tri8Cell (E X Y Z : ℕ → ℝ) (F : ℝ × ℝ × ℝ → ℝ) : Prop :=
  ∃ N : ℕ, 6 ≤ N ∧ ∀ a b c : ℝ,
    |a-X N| ≤ E N → |b-Y N| ≤ E N → |c-Z N| ≤ E N → 0 < F (a,b,c)

theorem tri8_cell_iff {E X Y Z : ℕ → ℝ} {x y z : ℝ} {F : ℝ × ℝ × ℝ → ℝ}
    (he : Tendsto E atTop (𝓝 0))
    (hx : ∀ N, 6 ≤ N → |x-X N| ≤ E N)
    (hy : ∀ N, 6 ≤ N → |y-Y N| ≤ E N)
    (hz : ∀ N, 6 ≤ N → |z-Z N| ≤ E N)
    (hf : ContinuousAt F (x,y,z)) :
    Tri8Cell E X Y Z F ↔ 0 < F (x,y,z) := by
  constructor
  · rintro ⟨N,hN,h⟩
    exact h x y z (hx N hN) (hy N hN) (hz N hN)
  intro hp
  obtain ⟨δ,hδ,hfδ⟩ := Metric.continuousAt_iff.mp hf _ hp
  obtain ⟨N,hN,hε⟩ := ((eventually_ge_atTop (6:ℕ)).and
    (he.eventually (gt_mem_nhds (show (0:ℝ) < δ/2 by linarith)))).exists
  refine ⟨N,hN,?_⟩
  intro a b c ha hb hc
  have hbnd (u v w : ℝ) (hu : |u-w| ≤ E N) (hv : |v-w| ≤ E N) : |u-v| < δ := by
    have hl := abs_sub_le u w v
    rw [abs_sub_comm w v] at hl
    change E N < δ/2 at hε
    linarith only [hu,hv,hl,hε]
  have hd : dist (a,b,c) (x,y,z) < δ := by
    simp only [Prod.dist_eq,Real.dist_eq,max_lt_iff]
    exact ⟨hbnd _ _ _ ha (hx N hN),hbnd _ _ _ hb (hy N hN),hbnd _ _ _ hc (hz N hN)⟩
  have h := hfδ hd
  rw [Real.dist_eq] at h
  linarith only [(abs_lt.mp h).1]

end Selection
