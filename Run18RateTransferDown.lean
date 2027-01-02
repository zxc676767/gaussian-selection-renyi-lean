import Run18TraceSupportSizes
import Orbit11Dimension

/-! Changing the ambient dimension preserves every minimizing support size that still fits. This applies at arbitrary order above one. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {d k : ℕ}

theorem ratetransfer18_down (hu : 0 < u) (hd : d ≤ n) (hk : k ≤ d+1)
    (hw : k ∈ trsupp18Sizes n u h) : k ∈ trsupp18Sizes d u h ∧
      orbit11Answer false (d+1) (1+u) h = orbit11Answer false (n+1) (1+u) h := by
  have ha := lt_add_of_pos_right (1:ℝ) hu
  have hs : k ∈ Orbit11Supports false (n+1) (1+u) h := (orbit11_supports_iff ha).mpr hw
  obtain ⟨i,j,l,S,rfl,ht⟩ := hs
  obtain ⟨z,hz,he⟩ := (S.has_winner ha le_rfl le_rfl).mp ht
  have hv := S.min_transfer ha hk (Nat.succ_le_succ hd) hz he
  refine ⟨?_,hv.symm.trans he⟩
  apply (orbit11_supports_iff (n:=d+1) (upper:=false) (h:=h) ha).mp
  exact ⟨i,j,l,S.change hk,rfl,((S.change hk).has_winner ha le_rfl le_rfl).mpr ⟨z,hz,hv⟩⟩

end Selection
