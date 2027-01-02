import Run18PhaseVertexPower
import Run18PhaseVertexLaw

/-! Convergence to the surviving law in the original dimension. No permuting subsequence is needed. -/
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

theorem phasevertex18_masses (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) (hh : h ≤ log ↑(k+l : ℕ)) :
    Tendsto (phasevertex18A k l m α h) (𝓝[>] 0) (𝓝 (phasevertex18X k l α h)) ∧
    Tendsto (phasevertex18B k l m α h) (𝓝[>] 0) (𝓝 (phasevertex18Y k l α h)) ∧
    Tendsto (phasevertex18C k l m α h) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨a,b,hA,hB,hp⟩ := phasevertex18_power_limit ha hk hl hm lo hi hh
  obtain ⟨he,hf⟩ := phasevertex18_unique ha hk hl hp (phasevertex18_targets ha hk hl lo hh)
  rw [he] at hA
  rw [hf] at hB
  exact ⟨hA,hB,phasevertex18_last ha hk hl hm lo hi hh⟩

theorem phasevertex18_converge (ha : 1 < α) (hk : 0 < k) (hl : 0 < l) (hm : 0 < m)
    (lo : log k < h) (hi : h < log ((k:ℝ)+l+m)) (hh : h ≤ log ↑(k+l : ℕ)) (hn : k+l+m ≤ n) :
    Tendsto (fun u => orbit11Law α h u hn) (𝓝[>] 0) (𝓝 (phasevertex18Law α h hn)) := by
  obtain ⟨hA,hB,hC⟩ := phasevertex18_masses ha hk hl hm lo hi hh
  apply tendsto_pi_nhds.mpr
  intro i
  simp only [phasevertex18Law,orbit11Law,Orbit11Block.ray,Orbit11Block.canon_eval]
  by_cases he : i.val < k
  · simp only [if_pos he]
    exact hA
  simp only [if_neg he]
  by_cases hf : i.val < k+l
  · simp only [if_pos hf]
    exact hB
  simp only [if_neg hf]
  by_cases hg : i.val < k+l+m
  · simp only [if_pos hg]
    exact hC
  simp only [if_neg hg]
  exact tendsto_const_nhds

end Selection
