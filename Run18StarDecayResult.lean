import Run18StarDecayPath
import Run18StarPowerSum

/-! The critical normalization and a fixed-alphabet form of the
uniform estimate. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {k a r u d : ℝ}

variable {ι : Type*} {F : Filter ι} {b f : ι → ℝ} {m : ℝ}

variable {N : ι → ℕ} {c : ℝ}

theorem star18_normalized [∀ i, NeZero (N i)]
    {P : ∀ i, Fin (N i) → ℝ} {J : ∀ i, Fin (N i)}
    (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hl : Tendsto (fun i => b i * log (N i)) F (𝓝 c))
    (hc : c < horizon18Z/6) (q : ℕ)
    (hv : ∀ᶠ i in F, Law (P i) ∧ entropy (1+b i) (P i) = f i ∧
      ∀ k, P i k ≤ P i (J i)) :
    Tendsto (fun i => centerlaw18K (b i)^q *
      (star18Cost (P i) (J i) - gaussianWidth (P i)) / centerlaw18R (b i)) F (𝓝 0) := by
  have hu : c/horizon18Z < 1/6 := (div_lt_iff₀ centerlaw18_z).mpr (by linarith only [hc])
  have hs : 2*(c/horizon18Z)+1 < 4/3 := by linarith only [hu]
  simpa only [Real.rpow_one] using star18_decay_tendsto hp hb hm hl hs q hv

theorem star18_fixed (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (d : ℕ) (hr : r < 4/3) (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in F, ∀ (p : Fin (d+1) → ℝ), Law p →
      entropy (1+b i) p = f i → (∀ k, p k ≤ p 0) →
      |centerlaw18K (b i)^q * ((∑ k : Fin d, √2 * bin18G (p k.succ)) -
        gaussianWidth p) / centerlaw18R (b i)^r| < ε := by
  have hl : Tendsto (fun i => b i * log ((d+1 : ℕ) : ℝ)) F (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_nhdsWithin_iff.mp hb).1.mul_const (log ((d+1 : ℕ) : ℝ))
  have hc : 2*((0:ℝ)/horizon18Z)+r < 4/3 := by simpa using hr
  filter_upwards [star18_decay_path (N := fun _ => d+1) hp hb hm hl hc q hε] with i hi
  intro p hu he hj
  rw [←star18_succ hu]
  exact hi p 0 hu he hj

end Selection
