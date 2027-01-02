import Run18WideLowerFlat

/-! Compare the normalized cost with the compactified support term and the threshold of the reference atom. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem widelower18_scale (hn : 0 < n) (ha : 1 < 1+u) (hh : h ∈ Ioo 0 (log 2))
    (ho : Orbit11Opt false (1+u) h p) (hf : ∀ i, 0 < p i) (hj : ∀ i, p i ≤ p j)
    (hk : 0 < centerlaw18K u) :
    (1-p j)/centerlaw18R u * (√2*wideindex18W n (centerlaw18K u) +
      rare18L (1-p j)/√(centerlaw18K u) - 8/√(centerlaw18K u)) ≤
      gaussianWidth p / centerlaw18R u / √(centerlaw18K u) := by
  have hr := centerlaw18_radius u
  have hs := div_nonneg (sub_nonneg.mpr (law_le_one ho.1 j)) hr.le
  refine (mul_le_mul_of_nonneg_left (sub_le_sub (add_le_add (wideindex18_le n hk) le_rfl) le_rfl) hs).trans ?_
  rw [←add_div,←sub_div,div_mul_div_comm,←div_div]
  exact div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (widelower18_flat hn ha hh ho hf hj) hr.le) (sqrt_nonneg _)

end Selection
