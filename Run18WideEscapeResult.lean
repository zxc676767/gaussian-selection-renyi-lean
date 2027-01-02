import Run18WideEscapeMass

/-! Along any family of strict decreases the smaller support and the earlier scaled entropy both escape to infinity. The parameters vary along an arbitrary filter. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem wideescape18_rung (r : ℕ) : (r:ℝ) ≤ rung18Next (r+1) := by
  have hs : (r:ℝ) ≤ √(((r+1:ℕ):ℝ)*((r+1+1:ℕ):ℝ)) := by
    apply Real.le_sqrt_of_sq_le
    push_cast
    nlinarith [(Nat.cast_nonneg (α:=ℝ) r)]
  exact hs.trans (le_mul_of_one_le_left (sqrt_nonneg _) (one_le_exp_iff.mpr zero_le_one))

theorem wideescape18_result {X Y : ι → ℝ} {D J L : ι → ℕ}
    (hb : Tendsto b F (𝓝[>] 0))
    (hr : ∀ᶠ i in F, 0 < X i ∧ X i < Y i ∧
      J i ∈ trsupp18Sizes (D i) (b i) (X i) ∧ L i ∈ trsupp18Sizes (D i) (b i) (Y i) ∧
      L i < J i) :
    Tendsto L F atTop ∧ Tendsto (fun i => centerlaw18M (b i) (X i)) F atTop := by
  constructor
  · apply tendsto_atTop.2
    intro k
    filter_upwards [hr,hb.eventually (wideescape18_finite k)] with i hi hu
    exact (hu _ _ _ hi.1 hi.2.1 _ hi.2.2.1 _ hi.2.2.2.1 hi.2.2.2.2).le
  apply tendsto_atTop.2
  intro c
  obtain ⟨r,hc⟩ := exists_nat_gt c
  filter_upwards [hr,hb.eventually (wideescape18_mass r)] with i hi hu
  have hh := hu _ _ _ hi.1 hi.2.1 _ hi.2.2.1 _ hi.2.2.2.1 hi.2.2.2.2
  exact (hc.le.trans (wideescape18_rung r)).trans hh.2.1.le

end Selection
