import Run18RateWidthSum
import Run18RateWidthDeviation

/-! First correction to the actual centered Gaussian width. No optimality hypothesis is imposed on the path of laws. -/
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

theorem ratewidth18_result (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, Law (P i) ∧ entropy (1+b i) (P i) = f i ∧
      ∀ k, P i k ≤ P i (J i))
    (hy : Tendsto (fun i => tailwidth18Y (P i) (J i) (b i)) F (𝓝 v)) :
    Tendsto (fun i => (tailwidth18Z (P i) (b i) (f i) -
      tailtay18C * shiftpair18Cost (tailwidth18Y (P i) (J i) (b i))) / ratescale18R (b i))
      F (𝓝 (ratequant18A * ratewidth18P v)) := by
  have hs : ∀ᶠ i in F, ∀ k, 0 ≤ tailwidth18Y (P i) (J i) (b i) k :=
    hv.mono fun i hi => (tailmass18_delete hi.1 (J i) (centerlaw18_radius _)).1
  have ht := (ratewidth18_deviation hp hb hm hv).add (ratewidth18_sum hb hy hs)
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards with i
  rw [← add_div,sub_add_sub_cancel]

end Selection
