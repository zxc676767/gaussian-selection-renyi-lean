import Run18TailWidthUniform

/-! The full error goes to zero uniformly throughout every
fixed-dimensional entropy fiber. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P : ∀ i, Fin (N i+1) → ℝ} {J : ∀ i, Fin (N i+1)}

variable {a ε : ℝ}

theorem tailwidth18_cut (hb : Tendsto b F (𝓝[>] 0)) (n : ℕ) :
    ∀ᶠ i in F, ((n+1:ℕ) : ℝ) ≤ exp (1/12*centerlaw18K (b i)) := by
  have hl : Tendsto (fun i => b i*log ((n+1:ℕ):ℝ)) F (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_nhdsWithin_iff.mp hb).1.mul_const
      (log ((n+1:ℕ):ℝ))
  exact star18_growth (N:=fun _ => n+1) hb hl (by norm_num)

theorem tailwidth18_fixed (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (n : ℕ) (he : 0 < ε) :
    ∀ᶠ i in F, ∀ (p : Fin (n+1) → ℝ) (j : Fin (n+1)), Law p →
      entropy (1+b i) p = f i → (∀ k, p k ≤ p j) →
      |tailwidth18Z p (b i) (f i) - tailtay18C * shiftpair18Cost
        (tailwidth18Y p j (b i))| < ε := by
  have hn : 0 < (n:ℝ)+1 := by positivity
  have ht := tailwidth18_uniform hp hb hm (show (1:ℝ)/12 < 1/6 by norm_num) (div_pos he hn)
  filter_upwards [tailwidth18_cut hb n,ht] with i hi hh
  intro p j hu hv hj
  simpa only [div_mul_cancel₀ _ hn.ne'] using hh n p j hi hu hv hj

end Selection
