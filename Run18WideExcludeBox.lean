import Run18WideMassResult
import Run18StarPowerWindow

/-! Simultaneous compact bounds for the normalized tail mass and the truncated support parameter. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {P : ∀ i, Fin (N i+1) → ℝ} {J : ∀ i, Fin (N i+1)}

theorem wideexclude18_box (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, Law (P i) ∧ entropy (1+b i) (P i) = f i ∧ ∀ k, P i k ≤ P i (J i))
    (he : ∀ᶠ i in F, exp (49/100*centerlaw18K (b i)) ≤ (N i:ℝ)) :
    ∀ᶠ i in F, (1-P i (J i))/centerlaw18R (b i) ∈ Icc (0:ℝ) (m+1) ∧
      wideindex18W (N i) (centerlaw18K (b i)) ∈ Icc (7/10:ℝ) (11/10) := by
  filter_upwards [hv,he,star18_window hp hb hm,
    (centerlaw18_escape hb).eventually (eventually_gt_atTop 0)] with i hi hh ht hk
  have hr := centerlaw18_radius (b i)
  exact ⟨⟨div_nonneg (sub_nonneg.mpr (law_le_one hi.1 _)) hr.le,
    (div_le_iff₀ hr).mpr (ht _ _ _ hi.1 hi.2.1 hi.2.2)⟩,wideindex18_box hk hh⟩

end Selection
