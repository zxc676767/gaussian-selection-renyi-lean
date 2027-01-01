import Run18AtlasTest
import Run18TerminalBound
import Grow18Cuts
import Cut18Exact

/-! The greatest excess order at a fixed adjacent cut. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection


def envelope18Peak (j : ℕ) :=
  sSup ((orbit12Cut (j+1) j) '' Icc 0 (orbit11UniformWidth j)) - 1

variable {j : ℕ} {b : ℝ}

theorem envelope18_peak (hj : 2 ≤ j) :
    ∃ w ∈ Icc 0 (orbit11UniformWidth j),
      orbit12Cut (j+1) j w = 1+envelope18Peak j ∧
      ∀ u ∈ Icc 0 (orbit11UniformWidth j), orbit12Cut (j+1) j u ≤ 1+envelope18Peak j := by
  have hp : 0 < j := by omega
  have hd := Nat.le_succ j
  obtain ⟨w,hw,hm⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (relay18_width hp hd)) (orbit12_cut_continuous hp hd)
  have hg : IsGreatest (orbit12Cut (j+1) j '' Icc 0 (orbit11UniformWidth j))
      (orbit12Cut (j+1) j w) := by
    refine ⟨⟨w,hw,rfl⟩,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact isMaxOn_iff.mp hm u hu
  have he : 1+envelope18Peak j = orbit12Cut (j+1) j w := by
    rw [envelope18Peak,hg.csSup_eq];ring
  exact ⟨w,hw,he.symm,fun u hu => (isMaxOn_iff.mp hm u hu).trans_eq he.symm⟩

theorem envelope18_positive (hj : 2 ≤ j) : 0 < envelope18Peak j := by
  letI : NeZero j := ⟨by omega⟩
  have hp : 0 < j := by omega
  have hw : 0 < orbit11UniformWidth j :=
    (relay18_width (by decide : 0 < 1) (show 1 ≤ j from hp)).trans_lt
      (orbit12_uniform_lt (by decide) (by omega : 1 < j))
  have h₁ := (grow18_cut hp (Nat.lt_succ_self j) ⟨hw,le_rfl⟩).1
  obtain ⟨_,_,_,hu⟩ := envelope18_peak hj
  linarith only [h₁,hu _ ⟨hw.le,le_rfl⟩]

end Selection
