import Run18WideAllResult
import Run18WideEventResult

/-! Up to and including the last tabulated event the entire family of minima is given by the same finite table in all larger dimensions. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem widewindow18_low (r : ℕ) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ h > (0:ℝ), h ≤ rateuniversal18H r u →
      ∀ n ≥ r+2, tinytable18Law n (r+2) u h := by
  have hb : Tendsto (fun u : ℝ => u) (𝓝[>] 0) (𝓝[>] 0) := tendsto_id
  have hx : rung18Next (r+1) < rung18Next (r+2) := rung18_step (Nat.succ_pos _) (by omega)
  filter_upwards [wideall18_result (r+1),(tinyevent18_limit r).eventually (gt_mem_nhds hx),
    centerlaw18_d_pos hb,self_mem_nhdsWithin] with u ht he hd hu
  intro h hh hh' n hn
  have hm := ((centerlaw18_mono hu hd).monotone hh').trans he.le
  have hi := ((ht h hh hm).2 n (by omega)).1
  rwa [min_eq_right hn] at hi

end Selection
