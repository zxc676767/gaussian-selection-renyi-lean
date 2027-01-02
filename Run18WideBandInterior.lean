import Run18WideBandBelow
import Run18WideWindowResult

/-! The only support between consecutive fixed events is the common support of the two ties. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem wideband18_interior (r : ℕ) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ n ≥ r+3, ∀ h > (0:ℝ),
      rateuniversal18H r u < h → h < rateuniversal18H (r+1) u →
      trsupp18Sizes n u h = {r+3} := by
  filter_upwards [widewindow18_high r,wideband18_below (r+1),widewindow18_result (r+1)]
    with u ha hb hw
  intro n hn h hp hl hr
  have he (k : ℕ) (hk : k ∈ trsupp18Sizes n u h) : k = r+3 := by
    have hx := (ha h hp hl).2 n (by omega) k hk
    have hy := hb n hn h hp hr k hk
    omega
  obtain ⟨j,hj,_⟩ := (hw.2 n hn h hp).1.mpr hr.le
  ext k
  rw [Set.mem_singleton_iff]
  exact ⟨he k,fun hk => (hk.trans (he j hj).symm).symm ▸ hj⟩

end Selection
