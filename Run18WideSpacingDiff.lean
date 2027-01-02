import Run18WideLogResult

/-! Subtracting two logarithmic laws cancels both the singular centering and the leading correction. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem widespacing18_diff {φ ψ : ℝ → ℝ} (hp : 0 < m) (hq : 0 < x)
    (hf : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < φ u)
    (hg : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < ψ u)
    (hl : Tendsto (fun u => (log (φ u)-widelog18Base u m)/ratescale18R u) (𝓝[>] 0) (𝓝 a))
    (hr : Tendsto (fun u => (log (ψ u)-widelog18Base u x)/ratescale18R u) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun u => (log (φ u / ψ u)-log (m/x))/ratescale18R u) (𝓝[>] 0) (𝓝 0) := by
  have ht := hl.sub hr
  rw [sub_self] at ht
  apply ht.congr'
  filter_upwards [hf,hg] with u hu hv
  rw [← sub_div,widelog18Base,widelog18Base,log_mul hp.ne' centerlaw18_pos.ne',
    log_mul hq.ne' centerlaw18_pos.ne',log_div hu.ne' hv.ne',log_div hp.ne' hq.ne']
  ring

end Selection
