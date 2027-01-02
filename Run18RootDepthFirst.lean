import Run18RootDepthBound
import Run18RootStopResult

/-! The least depth at which consecutive counts agree exists for a finite zero set and requires no supplied bound. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n k l m : ℕ} {α h u d : ℝ}

variable {F : ℝ → ℝ} {a b x : ℝ} {j : ℕ}

def rootdepth18Stable (F : ℝ → ℝ) (a b : ℝ) : Set ℕ :=
  {j | (orbit11Hits F j a b).card = (orbit11Hits F (j+1) a b).card}

def rootdepth18First (F : ℝ → ℝ) (a b : ℝ) := sInf (rootdepth18Stable F a b)

theorem rootdepth18_first (hc : ContinuousOn F (Ioo 0 1)) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hf : (rootdepth18Set F a b).Finite) :
    IsLeast (rootdepth18Stable F a b) (rootdepth18First F a b) ∧
    rootdepth18First F a b ≤ (rootdepth18Set F a b).ncard := by
  have hh : (rootdepth18Set F a b).ncard ∈ rootdepth18Stable F a b :=
    (rootstop18_result hc ha hb).mpr (rootdepth18_bound hc ha hb hf)
  exact ⟨⟨Nat.sInf_mem ⟨_,hh⟩,fun _ h => Nat.sInf_le h⟩,Nat.sInf_le hh⟩

end Selection
