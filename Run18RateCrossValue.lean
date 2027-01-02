import Run18RateCrossFlat
import Run18RateShapeResult

/-! First order approximation of the exact centered width for an arbitrary positive number of equal followers. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

def ratecross18V (n : ℕ) (u h : ℝ) :=
  tailtay18C * ratedil18D u * (ratedil18M u h * (rung18P (ratedil18M u h) n+1))

theorem ratecross18_value (n : ℕ) [NeZero n] (hp : 0 < m)
    (hb : Tendsto b F (𝓝[>] 0))
    (hf : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) :
    Tendsto (fun i => (tailcurve18Z n (b i) (f i) - ratecross18V n (b i) (f i)) /
      ratescale18R (b i)) F (𝓝 0) := by
  have hs := (tendsto_nhdsWithin_iff.mp hb).2.and (centerlaw18_domain hp hb hf)
  have hv : ∀ᶠ i in F, Law (trcross18P n (b i) (f i)) ∧
      entropy (1+b i) (trcross18P n (b i) (f i)) = f i ∧
        ∀ k, trcross18P n (b i) (f i) k ≤ trcross18P n (b i) (f i) 0 := by
    filter_upwards [hs] with i hi
    obtain ⟨hy,he⟩ := trchart18_exact n hi.1 hi.2.2.1
    exact ⟨tailcurve18_law hy,he,tailcurve18_leader hy⟩
  apply (rateshape18_result (J:=fun _ => 0) hp hb hf hv).congr'
  filter_upwards [hs,rateshape18_set (J:=fun _ => 0) hp hb hf hv] with i hi hq
  rw [trcross18_width n hi.1 hi.2.2.1,ratecross18_flat n hq,trcross18_cost,ratecross18V]

end Selection
