import Run18TailAnswerGap
import Run18TailAnswerCoefficient
import Run18TailAnswerBinary

/-! A positive asymptotic equivalent for the spread in ambient
dimension at least three. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P Q : ι → Fin (n+1) → ℝ} {J L : ι → Fin (n+1)}
variable {v w : Fin n → ℝ}
variable {e : ι → ℝ} {upper : Bool}

variable {c : ℕ}

theorem tailans18_equivalent (hc : 1 ≤ c) (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) :
    Tendsto (fun i => tailans18Range (c+1) (b i) (f i) /
      (tailans18Coeff c m * centerlaw18R (b i) / (√(centerlaw18K (b i)))^3))
      F (𝓝 1) := by
  have ht : Tendsto (fun i => (√(centerlaw18K (b i)))^3 *
      (tailans18Range (c+1) (b i) (f i)/centerlaw18R (b i))) F
      (𝓝 (tailans18Coeff c m)) := tailans18_gap hc hp hb hm
  have hh := ht.div_const (tailans18Coeff c m)
  rw [div_self (tailans18_pos hc hp).ne'] at hh
  apply hh.congr'
  exact Eventually.of_forall fun i => by
    dsimp only
    rw [div_div_eq_mul_div]
    simp only [div_eq_mul_inv,mul_inv]
    ring

theorem tailans18_separate (hc : 1 ≤ c) (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) :
    ∀ᶠ i in F, 0 < tailans18Range (c+1) (b i) (f i) := by
  have ht := tailans18_gap hc hp hb hm
  filter_upwards [ht.eventually (lt_mem_nhds (tailans18_pos hc hp))] with i hi
  apply lt_of_not_ge
  intro hl
  exact (not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (sqrt_nonneg _) _)
    (div_nonpos_of_nonpos_of_nonneg hl (centerlaw18_radius _).le))) hi

end Selection
