import Run18TailWidthPath

/-! The centering cancels from the difference of two exact
Gaussian widths with the same order and entropy. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P Q : ι → Fin (n+1) → ℝ} {J L : ι → Fin (n+1)}
variable {v w : Fin n → ℝ}

theorem tailwidth18_sub (p q : Fin (n+1) → ℝ) (u h : ℝ) :
    tailwidth18Z p u h - tailwidth18Z q u h =
      (√(centerlaw18K u))^3 * ((gaussianWidth p-gaussianWidth q)/centerlaw18R u) := by
  unfold tailwidth18Z
  ring

theorem tailwidth18_gap (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, Law (P i) ∧ entropy (1+b i) (P i) = f i ∧
      ∀ k, P i k ≤ P i (J i))
    (hw : ∀ᶠ i in F, Law (Q i) ∧ entropy (1+b i) (Q i) = f i ∧
      ∀ k, Q i k ≤ Q i (L i))
    (hy : Tendsto (fun i => tailwidth18Y (P i) (J i) (b i)) F (𝓝 v))
    (hz : Tendsto (fun i => tailwidth18Y (Q i) (L i) (b i)) F (𝓝 w)) :
    Tendsto (fun i => (√(centerlaw18K (b i)))^3 *
      ((gaussianWidth (P i)-gaussianWidth (Q i))/centerlaw18R (b i)))
      F (𝓝 (tailtay18C * (shiftpair18Cost v - shiftpair18Cost w))) := by
  have ht := (tailwidth18_path hp hb hm hv hy).sub (tailwidth18_path hp hb hm hw hz)
  rw [←mul_sub] at ht
  exact ht.congr' (Eventually.of_forall fun i => tailwidth18_sub (P i) (Q i) (b i) (f i))

end Selection
