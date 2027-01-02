import Run18TailBranchProfile
import Run18TailFlatOrbit

/-! All placements with the given follower count have precisely the canonical width. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P Q : ι → Fin (n+1) → ℝ} {J L : ι → Fin (n+1)}
variable {v w : Fin n → ℝ}
variable {e : ι → ℝ} {upper : Bool}

variable {a : ℝ} {d l : ℕ} {q : Fin (n+1) → ℝ} {S : Finset (Fin n)}

theorem tailbr18_feasible (hl : 0 < l) (hn : l ≤ n) (ha : 1 < a)
    (hh : h ∈ Ioo 0 (log 2)) :
    Law (tailbr18Law hn a h) ∧ entropy a (tailbr18Law hn a h) = h ∧
      TwoPattern (tailbr18Law hn a h) 1 l ∧
      gaussianWidth (tailbr18Law hn a h) = tailbr18W l a h := by
  have hc : 1+0+l ≤ n+1 := by omega
  have H := tailbr18_param hl ha
  have hs : Orbit11Shape 1 0 l (1/2) := H.shape h hh
  have hv := hs.scale ha (H.lo h hh) (H.hi h hh)
  obtain ⟨hp,he,hw⟩ := orbit11_arc_feasible hs ha (H.lo h hh) (H.hi h hh) hc
  obtain ⟨hz,hy,hx⟩ := hs.ordered hv.1
  refine ⟨hp,he,⟨_,_,((Orbit11Block.canon hc).levels Nat.one_pos hl hz hy hx).two rfl⟩,?_⟩
  rw [tailbr18W,orbit11Track,if_neg hl.ne',orbit11_direct_scale hs ha hv]
  exact hw

theorem tailbr18_value (hl : 0 < l) (hn : l ≤ n) (ha : 1 < a)
    (hh : h ∈ Ioo 0 (log 2)) (hp : Law p) (he : entropy a p = h)
    (ht : TwoPattern p 1 l) : gaussianWidth p = tailbr18W l a h := by
  obtain ⟨hq,hf,hs,hw⟩ := tailbr18_feasible hl hn ha hh
  obtain ⟨σ,rfl⟩ := tailflat18_orbit ha hl hp he ht hq hf hs
  exact (gaussianWidth_perm _ σ).trans hw

end Selection
