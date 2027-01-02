import Run18TraceLawBase
import Run18CenterLawInvert

/-! All sufficiently small orders allow every mass parameter in a prescribed positive compact interval. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem tailcurve18_range (n : ℕ) (hx : 0 < x) (y : ℝ) (hb : Tendsto b F (𝓝[>] 0)) :
    ∀ᶠ i in F, Icc x y ⊆ tailcurve18Range n (b i) := by
  have ht := ((centerlaw18_zero hb).mul_const y).const_mul (n:ℝ)
  rw [zero_mul,mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with i hi
  intro t hv
  exact ⟨hx.trans_le hv.1, lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hv.2 (centerlaw18_radius _).le) (Nat.cast_nonneg _)) hi⟩

theorem tailcurve18_path (n : ℕ) (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hg : Tendsto g F (𝓝 m)) :
    ∀ᶠ i in F, g i ∈ tailcurve18Range n (b i) := by
  have ht := ((centerlaw18_zero hb).mul hg).const_mul (n:ℝ)
  rw [zero_mul,mul_zero] at ht
  filter_upwards [hg.eventually (lt_mem_nhds hp),
    ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with i hi hh
  exact ⟨hi,hh⟩

end Selection
