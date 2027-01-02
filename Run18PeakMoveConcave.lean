import Run18PeakMoveLaw

/-! Subtract the fixed labels' binary costs. Concavity of true Gaussian width along this affine path survives the normalization. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {i : Fin (n+1)} {P : ι → Fin (n+1) → ℝ} {I J : ι → Fin (n+1)}

def peakmove18A (p : Fin (n+1) → ℝ) (i j : Fin (n+1)) (u y : ℝ) :=
  tailcurve18K u * ((gaussianWidth (peakmove18P p i j u y) -
    peakmove18Other p i j quant18W)/centerlaw18R u)

def peakmove18V (p : Fin (n+1) → ℝ) (i j : Fin (n+1)) (u y : ℝ) :=
  peakmove18A p i j u y - tailcurve18D u * tailcurve18C 1 u y

theorem peakmove18_mix {d : ℝ} (ha : a+d = 1) :
    peakmove18P p i j u (a • x + d • y) =
      a • peakmove18P p i j u x + d • peakmove18P p i j u y := by
  ext k
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,peakmove18P]
  split
  · linear_combination -(p i+p j)*ha
  split
  · ring
  linear_combination -(p k)*ha

theorem peakmove18_concave
    (hw : ∀ z ∈ Icc x y, Law (peakmove18P p i j u z)) :
    ConcaveOn ℝ (Icc x y) (peakmove18A p i j u) := by
  refine ⟨convex_Icc x y,?_⟩
  intro z hz w hw' a d ha hd had
  have hc : ConcaveOn ℝ {p : Fin (n+1) → ℝ | Law p} gaussianWidth :=
    width_concaveOn (canonical_scores _).1 (canonical_scores _).2.1
  have ht := hc.2 (hw z hz) (hw w hw') ha hd had
  rw [← peakmove18_mix had] at ht
  simp only [smul_eq_mul] at ht ⊢
  have he := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (sub_le_sub ht (le_refl (peakmove18Other p i j quant18W)))
      (centerlaw18_radius u).le) (tailcurve18_K_nonneg u)
  unfold peakmove18A
  refine le_trans (le_of_eq ?_) he
  linear_combination -(tailcurve18K u * peakmove18Other p i j quant18W / centerlaw18R u) * had

end Selection
