import Circle12Domain

noncomputable section
open Set Metric
namespace Selection

/-- Extension hypothesis for one order. Only the two coordinate circles
and their translates in the diagonal direction are used. -/
def Chart12Extends (G : ℝ → ℝ → ℝ) (F : ℂ → ℂ → ℂ) : Prop :=
  ∀ x ∈ Icc (-0.25:ℝ) 2.25, ∀ y ∈ Icc (-0.25:ℝ) 4.25,
    (x*y*(x+y) ≠ 0 → F x y = G x y) ∧
    DiffContOnCl ℂ (fun z => F (chart12Move x z) y) (ball 0 41.5) ∧
    DiffContOnCl ℂ (fun z => F x (chart12Move y z)) (ball 0 41.5) ∧
    (∀ z ∈ sphere (0:ℂ) 41.5, Chart12Diagonal F (chart12Move x z) y) ∧
    (∀ z ∈ sphere (0:ℂ) 41.5, Chart12Diagonal F x (chart12Move y z))

variable {F : ℂ → ℂ → ℂ} {G : ℝ → ℝ → ℝ}

theorem chart12_regular (he : Chart12Extends G F)
    {x y : ℝ} (hx : x ∈ Icc (-0.25:ℝ) 2.25) (hy : y ∈ Icc (-0.25:ℝ) 4.25) :
    Circle12Regular (fun z => F (chart12Move x z) y) ∧
    Circle12Regular (fun z => F x (chart12Move y z)) := by
  obtain ⟨_,hl,hr,hd,hd'⟩ := he x hx y hy
  have hx' : x ∈ Icc (-0.25:ℝ) 4.25 := ⟨hx.1,by linarith only [hx.2]⟩
  have h1 : ‖(x:ℂ)‖ ≤ 5.75 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [hx.1,hx.2]
  have h2 : ‖(y:ℂ)‖ ≤ 5.75 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [hy.1,hy.2]
  exact ⟨⟨hl,fun z hz => chart12_bound (chart12_radius hx' hz) h2 (hd z hz)⟩,
    ⟨hr,fun z hz => chart12_bound h1 (chart12_radius hy hz) (hd' z hz)⟩⟩

theorem chart12_no_tie (i j : ℕ) :
    chart12Coord i * chart12Coord j * (chart12Coord i + chart12Coord j) ≠ 0 := by
  have h (k : ℕ) : chart12Coord k ≠ 0 := by
    intro hk
    unfold chart12Coord at hk
    have hm : (4:ℝ)*k = 43 := by linarith only [hk]
    have : 4*k = 43 := by exact_mod_cast hm
    omega
  refine mul_ne_zero (mul_ne_zero (h i) (h j)) ?_
  intro he
  unfold chart12Coord at he
  have hm : (4:ℝ)*(i+j) = 86 := by linarith only [he]
  have : 4*(i+j) = 86 := by exact_mod_cast hm
  omega

theorem chart12_grid (he : Chart12Extends G F) {i j : ℕ} (hi : i ≤ 114) (hj : j ≤ 214) :
    F (chart12Coord i) (chart12Coord j) = G (chart12Coord i) (chart12Coord j) :=
  (he _ (chart12_coord_left hi) _ (chart12_coord hj)).1 (chart12_no_tie i j)

end Selection
