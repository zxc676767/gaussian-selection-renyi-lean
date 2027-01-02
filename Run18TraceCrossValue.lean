import Run18TraceCrossLaw
import Run18TraceCrossAlgebra
import Run18TraceChartLimit

/-! The exact centered branch converges for all entropy paths with the same positive limiting mass. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem trcross18_value (n : ℕ) [NeZero n] (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hf : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) :
    Tendsto (fun i => tailcurve18Z n (b i) (f i)) F
      (𝓝 (tailtay18C*(m*(rung18P m n+1)))) := by
  have hs := (tendsto_nhdsWithin_iff.mp hb).2.and (centerlaw18_domain hp hb hf)
  have hd := trchart18_limit n hp hb hf
  have hv : ∀ᶠ i in F, Law (trcross18P n (b i) (f i)) ∧
      entropy (1+b i) (trcross18P n (b i) (f i)) = f i ∧
        ∀ k, trcross18P n (b i) (f i) k ≤ trcross18P n (b i) (f i) 0 := by
    filter_upwards [hs] with i hi
    obtain ⟨hy,he⟩ := trchart18_exact n hi.1 hi.2.2.1
    exact ⟨tailcurve18_law hy,he,tailcurve18_leader hy⟩
  have hy : Tendsto (fun i => tailwidth18Y (trcross18P n (b i) (f i)) 0 (b i))
      F (𝓝 (fun _ : Fin n => m/(n:ℝ))) := by
    simp only [trcross18_delete]
    exact tendsto_pi_nhds.mpr fun _ => hd
  have ht := tailwidth18_path (J:=fun _ => 0) hp hb hf hv hy
  rw [trcross18_cost] at ht
  exact ht.congr' (hs.mono fun _ hi => trcross18_width n hi.1 hi.2.2.1)

def trcross18Gap (n l : ℕ) (u h : ℝ) := tailcurve18Z n u h - tailcurve18Z l u h

theorem trcross18_gap (n l : ℕ) [NeZero n] [NeZero l] (hp : 0 < m)
    (hb : Tendsto b F (𝓝[>] 0))
    (hf : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) :
    Tendsto (fun i => trcross18Gap n l (b i) (f i)) F
      (𝓝 (trcross18A n l * m * (log m - log (rung18Cut n l)))) := by
  rw [←trcross18_factor (NeZero.pos _) (NeZero.pos _) hp]
  exact (trcross18_value n hp hb hf).sub (trcross18_value l hp hb hf)

end Selection
