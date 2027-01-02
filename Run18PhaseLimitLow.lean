import Run18PhaseLimitTheta
import Run18AngleCountResult

/-! Without rounding or a fixed positive cutoff, the limit of the actual phase integral is the exact stationary count plus one at every low entropy. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {x y a b c v e K L M β H : ℝ}
variable {F G : ℝ → ℝ} {w : ℝ}
variable {upper : Bool}
open MeasureTheory

theorem phaselimit18_low (ha : 1 < α) (hr : Orbit11Row upper k l m)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) (hh : h ≤ log ↑(k+l : ℕ)) :
    Tendsto (phaserank18C (scaletable18F k l m α h)) (𝓝[>] 0)
      (𝓝 ((rootdirect18Count k l m α h:ℝ) + 1)) := by
  obtain ⟨G,he,_,h₁,hf,_,hz,hs,hn⟩ := phaserow18_core ha hr hk hl hm lo hi
  have hθ := phaselimit18_theta ha hk hl hm lo hi hh he
  have hq := ((tendsto_const_nhds (x:=(rootdirect18Count k l m α h:ℝ))).add hθ).add_const (1/2)
  rw [show (rootdirect18Count k l m α h:ℝ) + 1/2 + 1/2 =
    (rootdirect18Count k l m α h:ℝ) + 1 by ring] at hq
  apply hq.congr'
  filter_upwards [Ioo_mem_nhdsGT (anglecut18_unit ha (k+l+m)).1] with x hx
  have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨hx.1,hx.2.trans (anglecut18_unit ha (k+l+m)).2⟩
  have ht : rootdepth18Set G x 1 = rootdepth18Set G 0 1 := by
    apply Subset.antisymm (phaserank18_mono G hx.1.le)
    intro t ht
    have hrt : Orbit11Root k l m α h t := by rwa [hz] at ht
    exact ⟨⟨hx.2.trans (anglefloor18_result ha hl hrt hh),ht.1.2⟩,ht.2⟩
  rw [← phaserow18_tail (he.trans (scaletable18_f ha hk hm lo hi).symm) ⟨hx.1.le,hx'.2⟩,
    phaserank18_tail hf h₁ hs hx',ht,hn]

end Selection
