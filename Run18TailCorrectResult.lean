import Run18TailCorrectDecay
import Run18TailCorrectUniform
import Run18TailCorrectAlphabet

/-! Both corrections to the normalized binary sum are negligible
uniformly on the entire collection of admissible laws. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P : ∀ i, Fin (N i+1) → ℝ} {J : ∀ i, Fin (N i+1)}

def tailcorr18Net (p : Fin (n+1) → ℝ) (j : Fin (n+1)) (u h : ℝ) :=
  tailcorr18C u (tailcharge18E p j u h) -
    (√(centerlaw18K u))^3 * ((star18Cost p j - gaussianWidth p)/centerlaw18R u)

theorem tailcorr18_net {a ε : ℝ} (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (ha : a < 1/6) (q : ℕ) (he : 0 < ε) :
    ∀ᶠ i in F, ∀ (n : ℕ) (p : Fin (n+1) → ℝ) (j : Fin (n+1)),
      ((n+1:ℕ) : ℝ) ≤ exp (a*centerlaw18K (b i)) → Law p →
      entropy (1+b i) p = f i → (∀ k, p k ≤ p j) →
      |(centerlaw18K (b i))^q * tailcorr18Net p j (b i) (f i)| < ε := by
  filter_upwards [tailcorr18_uniform hp hb hm q (half_pos he),
    tailcorr18_overlap_uniform hp hb hm ha q (half_pos he)] with i hi hh
  intro n p j hn hu hv hj
  rw [tailcorr18Net,mul_sub]
  apply (abs_sub _ _).trans_lt
  exact (add_lt_add (hi n p j hu hv hj) (hh _ p j hn hu hv hj)).trans_eq (add_halves ε)

end Selection
