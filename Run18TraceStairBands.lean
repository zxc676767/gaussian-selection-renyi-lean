import Run18TraceStairSingle
import Run18TraceStairCuts
import Run18TailTieResult

/-! Simultaneous cuts for the entire compact set. This includes the two-label case, where the list is empty. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def trstair18Cuts (n : ℕ) (ε u : ℝ) (K : Set ℝ) (H : Fin (n-1) → ℝ) : Prop :=
  StrictMono H ∧ (∀ i : Fin (n-1), tailtie18Witness n (i.val+1) ε u (H i)) ∧
    ∀ h, centerlaw18M u h ∈ K → trrank18Sides n H (1+u) h

theorem trstair18_cuts (n : ℕ) (he : 0 < ε) {K : Set ℝ}
    (hK : IsCompact K) (hk : ∀ m ∈ K, 0 < m) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∃ H : Fin (n-1) → ℝ, trstair18Cuts n ε u K H := by
  have hb : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝[>] 0) := tendsto_id
  filter_upwards [trstair18_single n hK hk,tailtie18_witnesses n he,
    centerlaw18_d_pos hb,self_mem_nhdsWithin] with u hs hw hd hu
  have hm := centerlaw18_mono (show 0 < u from hu) hd
  choose H hH using hw
  refine ⟨H,?_,hH,fun _ hh => trstair18_sides hu hH hs hh⟩
  intro i j hij
  exact hm.lt_iff_lt.mp (tailtie18_order (Nat.succ_lt_succ hij) (hH i).2.1 (hH j).2.1)

end Selection
