import Run18TailWidthFixed
import Run18FillCompact

/-! The centered score along a path is determined by the vector
limit after deleting any largest coordinate. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P Q : ι → Fin (n+1) → ℝ} {J L : ι → Fin (n+1)}
variable {v w : Fin n → ℝ}

theorem tailwidth18_path (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, Law (P i) ∧ entropy (1+b i) (P i) = f i ∧
      ∀ k, P i k ≤ P i (J i))
    (hy : Tendsto (fun i => tailwidth18Y (P i) (J i) (b i)) F (𝓝 v)) :
    Tendsto (fun i => tailwidth18Z (P i) (b i) (f i)) F (𝓝 (tailtay18C*shiftpair18Cost v)) := by
  have ht : Tendsto (fun i => tailwidth18Z (P i) (b i) (f i) -
      tailtay18C * shiftpair18Cost (tailwidth18Y (P i) (J i) (b i))) F (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [hv,tailwidth18_fixed hp hb hm n he] with i hi hh
    rw [Real.dist_eq,sub_zero]
    exact hh _ _ hi.1 hi.2.1 hi.2.2
  have hs := ht.add ((((fill18_continuous n).tendsto v).comp hy).const_mul tailtay18C)
  simpa only [Function.comp_apply,sub_add_cancel,zero_add] using hs

end Selection
