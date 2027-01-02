import Run18AngleRankClip
import Run18AngleCountResult

/-! Every angular rank is retained when the phase integral is evaluated only on the certified interval. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {upper : Bool}

variable {x y : ℝ} {N j : ℕ}

def anglerank18U (k l m : ℕ) (α h : ℝ) (j : ℕ) :=
  orbit11Length (fun t =>
    (j:ℝ) < phaserank18C (scaletable18F k l m α h) (max (anglecount18Start k l m α h) t))

theorem anglerank18_result (ha : 1 < α) (hr : Orbit11Row upper k l m)
    (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) (j : ℕ) :
    anglerank18U k l m α h j = phaserank18At (scaletable18F k l m α h) j := by
  obtain ⟨G,he,_,h₁,hf,_,hz,hs,_⟩ := phaserow18_core ha hr hk hl hm lo hi
  obtain ⟨hx,_,hsafe⟩ := anglecount18_start (k := k) (m := m) (h := h) ha hl
  have hsafe' : ∀ t ∈ rootdepth18Set G 0 1, anglecount18Start k l m α h < t := by
    rw [hz]
    exact hsafe
  have he' := he.trans (scaletable18_f ha hk hm lo hi).symm
  apply orbit11_length_congr
  intro y hy
  have hv : max (anglecount18Start k l m α h) y ∈ Ico (0:ℝ) 1 :=
    ⟨le_trans hy.1.le (le_max_right _ _),max_lt hx.2 hy.2⟩
  rw [← phaserow18_tail he' hv,← phaserow18_tail he' ⟨hy.1.le,hy.2⟩]
  exact anglerank18_clip hf h₁ hs hx.2 hsafe' hy j

end Selection
