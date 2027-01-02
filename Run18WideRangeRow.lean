import Run18WideRangeGap
import Run18WideRankResult
import Run18WideRankBinary
import Run18WideEscapeResult

/-! Conditions for a row of the growing table, including exact tests, labeled ties and scale-sensitive error estimates. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def widerange18Row (r : ℕ) (u ε : ℝ) : Prop :=
  (∀ n : ℕ, ∀ h > (0:ℝ),
    r+3 ∈ trsupp18Sizes n u h ↔ r+2 ≤ n ∧
      h ∈ Icc (rateuniversal18H r u)
        (if n = r+2 then log ↑(r+3 : ℕ) else rateuniversal18H (r+1) u)) ∧
  (∀ n ≥ r+2, tinyevent18Exact n r u (rateuniversal18H r u) ∧
      ∀ h : ℝ, rateuniversal18Tie n r u h ↔ h = rateuniversal18H r u) ∧
  rateuniversal18H r u < rateuniversal18H (r+1) u ∧
  |(log (widerange18M r u) - log (rung18Next (r+1))) / ratescale18R u - ratedil18K| < ε ∧
  |(log (rateuniversal18H r u) - widelog18Base u (rung18Next (r+1))) /
    ratescale18R u - ratedil18K| < ε ∧
  |widerange18Error widerange18M r u| < ε ∧ |widerange18Error rateuniversal18H r u| < ε

theorem widerange18_row (r : ℕ) (he : 0 < ε) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), widerange18Row r u ε := by
  obtain ⟨hm,hh⟩ := widerange18_spacing r
  filter_upwards [widerank18_result r,wideevent18_result r,wideband18_result r,
    (widerange18_mass r).eventually (Metric.ball_mem_nhds _ he),
    (widespacing18_lower r).eventually (Metric.ball_mem_nhds _ he),
    hm.eventually (Metric.ball_mem_nhds _ he),hh.eventually (Metric.ball_mem_nhds _ he)]
    with u ht hw ho hm' hh' h0 h1
  rw [Real.dist_eq] at hm' hh' h0 h1
  rw [sub_zero] at h0 h1
  exact ⟨ht,hw.2,ho.1,hm',hh',h0,h1⟩

end Selection
