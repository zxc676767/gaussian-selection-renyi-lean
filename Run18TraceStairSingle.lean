import Run18TraceStairWindow
import Run18TraceCrossResult

/-! Every adjacent comparison is single crossing on a common compact set containing both the target range and all witness entropies in normalized coordinates. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem trstair18_single (n : ℕ) {K : Set ℝ}
    (hK : IsCompact K) (hk : ∀ m ∈ K, 0 < m) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ j : Fin (n-1),
      trcross18Single (j.val+1) (j.val+1+1) u (K ∪ trstair18Box n) := by
  apply eventually_all.mpr
  intro j
  apply trcross18_eventually (Nat.succ_pos _) (Nat.lt_succ_self _)
    (hK.union (show IsCompact (trstair18Box n) from isCompact_Icc))
  exact fun z hz => hz.elim (hk z) trstair18_pos

theorem trstair18_domain {K : Set ℝ} (hK : IsCompact K) (hk : ∀ m ∈ K, 0 < m) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ h, centerlaw18M u h ∈ K → h ∈ Ioo 0 (log 2) := by
  apply tailreg18_uniform hK centerlaw18M
  intro G f m hm hG hg
  have hb : Tendsto (fun u : ℝ => u) G (𝓝[>] 0) := tendsto_id.mono_left hG
  exact (centerlaw18_domain (hk m hm) hb hg).mono fun _ hi => hi.2.1

end Selection
