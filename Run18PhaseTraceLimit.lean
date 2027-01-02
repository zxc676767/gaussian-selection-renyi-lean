import Run18PhaseTraceTail
import Run18PhaseVertexResult

/-! The endpoint-corrected weighted trace has an improper limit on all entropy arcs, with the exact vertex rather than a cutoff-dependent correction. -/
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
variable {g : ℝ → ℝ}

def phasetrace18Left (k l m : ℕ) (α h : ℝ) :=
  if log ↑(k+l : ℕ) < h then orbit11Track (k+l) 0 m α h (1/2)
  else phasevertex18W k l α h

def phasetrace18T (k l m : ℕ) (α h : ℝ) (g : ℝ → ℝ) (x : ℝ) :=
  (∫ t in x..1, phasemoment18K k l m α h g t) -
    (g (phasetrace18Left k l m α h) + g (orbit11Track k 0 (l+m) α h (1/2)))/2

theorem phasetrace18_limit (ha : 1 < α) (hr : Orbit11Row upper k l m)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) (hg : ContDiff ℝ 1 g) :
    Tendsto (phasetrace18T k l m α h g) (𝓝[>] 0)
      (𝓝 (∑ u ∈ rootdirect18Row k l m α h, g (orbit11Track k l m α h u))) := by
  rcases lt_or_ge (log ↑(k+l : ℕ)) h with hh|hh
  · obtain ⟨hint,he⟩ := phasemoment18_result ha hr hk hl hm lo hi hh hg
    rw [← he]
    unfold phasetrace18T phasetrace18Left phasemoment18
    simp only [if_pos hh]
    exact (phaselimit18_primitive hint).sub_const _
  have hv := phasevertex18_result ha hk hl hm lo hi hh
  have hw := (hg.continuous.tendsto _).comp hv
  have hp := phaselimit18_theta ha hk hl hm lo hi hh (G:=phasechart18F k l m α h) (fun _ _ => rfl)
  let V := ∑ u ∈ rootdirect18Row k l m α h, g (orbit11Track k l m α h u)
  let X := g (phasevertex18W k l α h)
  let Y := g (orbit11Track k 0 (l+m) α h (1/2))
  have he : V + X*(1/2) + Y/2 - (X+Y)/2 = V := by ring
  have ht := (((hw.mul hp).const_add V).add_const (Y/2)).sub_const ((X+Y)/2)
  change Tendsto _ _ (𝓝 (V + X*(1/2) + Y/2 - (X+Y)/2)) at ht
  rw [he] at ht
  apply ht.congr'
  filter_upwards [phasetrace18_tail ha hr hk hl hm lo hi hg] with x hx
  rw [phasetrace18T,phasetrace18Left,if_neg (not_lt.mpr hh),hx.2]
  rfl

end Selection
