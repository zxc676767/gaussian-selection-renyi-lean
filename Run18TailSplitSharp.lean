import Run18LimitPeakSize
import Run18TailTransferTrap

/-! A unique strict leader of the rescaled tail persists under perturbations. -/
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

def tailsplit18Sharp (v : Fin n → ℝ) : Prop :=
  ∃ j, ∀ k, k ≠ j → v k < v j

theorem tailsplit18_open (n : ℕ) : IsOpen {v : Fin n → ℝ | tailsplit18Sharp v} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro v ⟨j,hj⟩
  have ht : ∀ᶠ w in 𝓝 v, ∀ k, k ≠ j → w k < w j := by
    apply eventually_all.mpr
    intro k
    by_cases hk : k = j
    · exact Eventually.of_forall fun _ h => (h hk).elim
    have ho := isOpen_lt (continuous_apply k : Continuous (fun z : Fin n → ℝ => z k))
      (continuous_apply j)
    exact (show ∀ᶠ w in 𝓝 v, w k < w j from ho.mem_nhds (hj k hk)).mono fun _ h _ => h
  exact ht.mono fun _ h => ⟨j,h⟩

theorem tailsplit18_sharp (ht : 1 < t) (j : Fin (n+1)) :
    tailsplit18Sharp (limitpeak18Split t j) := by
  refine ⟨j,?_⟩
  intro k hk
  rw [limitpeak18Split,if_neg hk,limitpeak18Split,if_pos rfl]
  exact ((div_lt_one (zero_lt_one.trans ht)).mpr ht).trans ht

end Selection
