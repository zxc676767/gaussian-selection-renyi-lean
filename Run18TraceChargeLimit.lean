import Run18TraceChargeDerivative
import Run18TraceLawRange

/-! The derivative in mass coordinates has a positive order-independent limit. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem tracech18_leader_limit (n : ℕ) (hb : Tendsto b F (𝓝[>] 0))
    (hg : Tendsto g F (𝓝 m)) :
    Tendsto (fun i => tracech18L n (b i) (g i) ^ b i) F (𝓝 1) := by
  have hl : Tendsto (fun i => tracech18L n (b i) (g i)) F (𝓝 1) := by
    simpa only [zero_mul,mul_zero,sub_zero] using
      (((centerlaw18_zero hb).mul hg).const_mul (n:ℝ)).const_sub 1
  simpa only [Real.rpow_zero] using hl.rpow (tendsto_nhdsWithin_iff.mp hb).1 (Or.inl one_ne_zero)

theorem tracech18_follower_limit (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hg : Tendsto g F (𝓝 m)) :
    Tendsto (fun i => (centerlaw18R (b i)*g i) ^ b i) F (𝓝 (exp (-horizon18Z))) := by
  have hl := (centerlaw18_pow_limit hb).mul
    (hg.rpow (tendsto_nhdsWithin_iff.mp hb).1 (Or.inl hp.ne'))
  rw [Real.rpow_zero,mul_one] at hl
  apply hl.congr'
  filter_upwards [hg.eventually (lt_mem_nhds hp)] with i hi
  exact (Real.mul_rpow (centerlaw18_radius _).le (le_of_lt hi)).symm

theorem tracech18_limit (n : ℕ) (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hg : Tendsto g F (𝓝 m)) :
    Tendsto (fun i => tracech18G n (b i) (g i)) F (𝓝 centerlaw18L) :=
  (tracech18_leader_limit n hb hg).sub (tracech18_follower_limit hp hb hg)

end Selection
