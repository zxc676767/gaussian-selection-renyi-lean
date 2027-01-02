import Run18RateShapeBase
import Run18RateDilResult

/-! In the transformed coordinates the first correction to the centered Gaussian width cancels for convergent paths. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {P Q : ι → Fin (n+1) → ℝ} {J L : ι → Fin (n+1)}
variable {v w : Fin n → ℝ}

theorem rateshape18_path (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, Law (P i) ∧ entropy (1+b i) (P i) = f i ∧
      ∀ k, P i k ≤ P i (J i))
    (hy : Tendsto (fun i => tailwidth18Y (P i) (J i) (b i)) F (𝓝 v)) :
    Tendsto (fun i => (tailwidth18Z (P i) (b i) (f i) -
      tailtay18C * ratedil18D (b i) * shiftpair18Cost
        (rateshape18V (P i) (J i) (b i) (f i))) / ratescale18R (b i))
      F (𝓝 0) := by
  have ht := (ratewidth18_result hp hb hm hv hy).sub
    (ratedil18_result hb (rateshape18_g hp hb hm hv) (rateshape18_shift hp hb hm hv) hy)
  rw [sub_self] at ht
  apply ht.congr'
  filter_upwards with i
  rw [← sub_div,sub_sub_sub_cancel_right]
  rfl

end Selection
