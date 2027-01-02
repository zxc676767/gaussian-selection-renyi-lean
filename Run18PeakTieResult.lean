import Run18PeakTieSplit
import Run18PeakTieUnion
import Run18PeakRightResult

/-! At the unique transition, the total number of labeled winners is N plus N times N minus one times the number of winning split parameters. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {d : ℕ}

theorem peaktie18_count (hc : 1 ≤ c) (hu : 0 < u) (hh : h ∈ Ioc 0 (log 2))
    (hf : peakpin18Flat c u h) (hs : peakpin18Split c u h)
    (hd : Upper17Complete (c+1+1) (1+u) h d) :
    let N := c+1+1
    let k := run18Weight N 1 1 (1+u) h d
    0 < k ∧ (tailsplit18Roots c (1+u) h).ncard = k ∧
      {p : Fin (c+1+1) → ℝ | Orbit11Opt true (1+u) h p}.ncard =
        N + N*(c+1)*k := by
  obtain ⟨he,hd',hf',hs'⟩ := peaktie18_union hc hu hh
  obtain ⟨hk,hr,hw⟩ := peaktie18_split hc hu hh hs hd
  refine ⟨hk,hr,?_⟩
  rw [he,ncard_union_eq hd' hf' hs',(peaktie18_flat hu hf).2,hw]

theorem peaktie18_result (hc : 1 < c) :
    ∀ᶠ u : ℝ in 𝓝[>] 0,
      let N := c+1+1
      let S := peakcut18H c u
      let k := run18Weight N 1 1 (1+u) S (run18First N (1+u) S)
      0 < k ∧ (tailsplit18Roots c (1+u) S).ncard = k ∧
        {p : Fin (c+1+1) → ℝ | Orbit11Opt true (1+u) S p}.ncard =
          N + N*(c+1)*k := by
  filter_upwards [self_mem_nhdsWithin,peakright18_result hc] with u hu he
  have hh : peakcut18H c u ∈ Ioc 0 (log 2) := ⟨he.1.interior.1,he.1.interior.2.le⟩
  obtain ⟨hf,hs⟩ := he.2 _ hh
  exact peaktie18_count hc.le hu hh (hf.mpr le_rfl) (hs.mpr le_rfl)
    (run18_least (lt_add_of_pos_right _ (show 0 < u from hu)) (ordmax18_domain hc.le hh)).1.1.2

end Selection
