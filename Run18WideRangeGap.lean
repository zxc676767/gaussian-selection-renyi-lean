import Run18WideRangeMass
import Run18WideSpacingAdjacent

/-! Relative errors of consecutive logarithmic spacings in mass and entropy are both little-oh of the displacement scale. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def widerange18Gap (r : ℕ) := log (((r+3:ℕ):ℝ) / ((r+1:ℕ):ℝ)) / 2

theorem widerange18_positive (r : ℕ) : 0 < widerange18Gap r := by
  apply half_pos
  apply Real.log_pos
  apply (one_lt_div (by positivity)).mpr
  exact_mod_cast (show r+1 < r+3 by omega)

def widerange18Error (A : ℕ → ℝ → ℝ) (r : ℕ) (u : ℝ) :=
  (log (A (r+1) u / A r u) - widerange18Gap r)/ratescale18R u/widerange18Gap r

theorem widerange18_spacing (r : ℕ) :
    Tendsto (widerange18Error widerange18M r) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (widerange18Error rateuniversal18H r) (𝓝[>] 0) (𝓝 0) := by
  have hp : 0 < rung18Next (r+1) := rung18_positive (Nat.succ_pos _) (Nat.succ_pos _)
  have hq : 0 < rung18Next (r+2) := rung18_positive (Nat.succ_pos _) (Nat.succ_pos _)
  have ht := (widerange18_mass (r+1)).sub (widerange18_mass r)
  rw [sub_self] at ht
  have hg : Tendsto (fun u => (log (widerange18M (r+1) u / widerange18M r u) -
      widerange18Gap r)/ratescale18R u) (𝓝[>] 0) (𝓝 0) := by
    apply ht.congr'
    filter_upwards [widerange18_pos r,widerange18_pos (r+1)] with u hu hv
    rw [← sub_div,widerange18Gap,← widespacing18_step,
      log_div hv.ne' hu.ne',log_div hq.ne' hp.ne']
    change (log (widerange18M (r+1) u) - log (rung18Next (r+2)) -
      (log (widerange18M r u) - log (rung18Next (r+1)))) / ratescale18R u = _
    ring
  constructor
  · simpa only [zero_div] using hg.div_const (widerange18Gap r)
  simpa only [zero_div] using (widespacing18_adjacent r).div_const (widerange18Gap r)

end Selection
