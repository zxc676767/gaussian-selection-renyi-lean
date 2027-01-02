import Run18TailTransferExact
import Run18FillResult
import Run18LimitPeakResult

/-! Explicit limiting shapes for both exact extrema, without
assuming uniqueness, strict positivity, or stability of the support. -/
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

theorem tailpass18_min [F.NeBot] [NeZero n] (hp : 0 < m)
    (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, Orbit11Opt false (1+b i) (f i) (P i) ∧
      ∀ k, P i k ≤ P i (J i))
    (hy : Tendsto (fun i => tailwidth18Y (P i) (J i) (b i)) F (𝓝 v)) :
    v ∈ fill18Family n m (rung18Index n m) ∪
      {p ∈ fill18Family n m (rung18Index n m+1) |
        rung18Index n m < n ∧ m = rung18Next (rung18Index n m)} := by
  rw [←fill18_explicit hp]
  exact tailpass18_exact hp hb hm hv hy

theorem tailpass18_max [F.NeBot] {c : ℕ} (hc : 1 ≤ c) (hp : 0 < m)
    {P : ι → Fin (c+1+1) → ℝ} {J : ι → Fin (c+1+1)} {v : Fin (c+1) → ℝ}
    (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, Orbit11Opt true (1+b i) (f i) (P i) ∧
      ∀ k, P i k ≤ P i (J i))
    (hy : Tendsto (fun i => tailwidth18Y (P i) (J i) (b i)) F (𝓝 v)) :
    (m ≤ splitgain18Threshold c ∧ v = limitpeak18Equal c m) ∨
    (splitgain18Threshold c ≤ m ∧ ∃ i, v = limitpeak18Split (splitgain18Big c m) i) :=
  (limitpeak18_iff hc hp).mp (tailpass18_exact hp hb hm hv hy)

end Selection
