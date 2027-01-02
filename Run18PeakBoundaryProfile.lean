import Run18PeakPinBase
import Run18TailBranchFeasible
import Orbit11Inverse

/-! Every split law has a continuous feasible continuation as entropy varies, keeping its shape parameter fixed. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {c : ℕ}

theorem peakbd18_param (hc : 1 ≤ c) (ha : 1 < a) (ht : t ∈ Ioo (0:ℝ) 1) :
    Orbit11Param (Ioo 0 (log 2)) 1 1 c (fun _ => a) (fun h => h) (fun _ => t) := by
  refine ⟨Nat.one_pos,hc,continuousOn_const,continuousOn_id,continuousOn_const,
    fun _ _ => ha,fun h hh => ?_,fun h hh => ?_,fun _ _ => ht⟩
  · simpa only [Nat.cast_one,log_one] using hh.1
  exact hh.2.trans_le (log_le_log (by norm_num) (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) c]))

theorem peakbd18_curve (hc : 1 ≤ c) (ha : 1 < a) (ht : t ∈ Ioo (0:ℝ) 1)
    (hh : h ∈ Ioo 0 (log 2)) :
    ∃ p : Fin (c+1+1) → ℝ, Law p ∧ entropy a p = h ∧
      gaussianWidth p = orbit11Track 1 1 c a h t := by
  have H := peakbd18_param hc ha ht
  have hs : Orbit11Shape 1 1 c t := H.shape h hh
  have hn : 1+1+c ≤ c+1+1 := by omega
  obtain ⟨hp,he,hw⟩ := orbit11_arc_feasible hs ha (H.lo h hh) (H.hi h hh) hn
  refine ⟨_,hp,he,?_⟩
  rw [hw,orbit11Track,if_neg (by omega : c ≠ 0),orbit11Width,
    orbit11_direct_eq hs ha (H.lo h hh) (H.hi h hh)]

theorem peakbd18_split {p : Fin (c+1+1) → ℝ} (hc : 1 ≤ c) (ha : 1 < a)
    (hp : Law p) (he : entropy a p = h) (hs : tailsplit18Shape p) :
    ∃ t ∈ Ioo (0:ℝ) 1, gaussianWidth p = orbit11Track 1 1 c a h t := by
  obtain ⟨x,y,z,L⟩ := hs
  obtain ⟨ht,_,_,hw⟩ := L.inverse ha hp he
  exact ⟨_,ht,by rw [orbit11Track,if_neg (by omega : c ≠ 0)]; exact hw⟩

end Selection
