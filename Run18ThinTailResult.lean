import Run18ThinTailOverlap
import Run18TailWidthIdentity

/-! Uniform deviation bound for minimizing laws with at most exponentially many positive followers. The ambient dimension is unrestricted. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem thintail18_result (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (ha : a < 1/2) (q : ℕ) (he : 0 < ε) :
    ∀ᶠ i in F, ∀ (n : ℕ) (p : Fin (n+1) → ℝ) (j : Fin (n+1)),
      ((star18Set p j).card : ℝ) ≤ exp (a*centerlaw18K (b i)) →
      Orbit11Opt false (1+b i) (f i) p → (∀ k, p k ≤ p j) →
      |(centerlaw18K (b i))^q * (tailwidth18Z p (b i) (f i) -
        ∑ k, tailcost18U (b i) (tailwidth18Y p j (b i) k))| < ε := by
  filter_upwards [thintail18_overlap hp hb hm ha q (half_pos he),
    tailcorr18_uniform hp hb hm q (half_pos he)] with i hi hh
  intro n p j hn ho hj
  rw [tailwidth18_identity ho.1 j,add_sub_cancel_left,tailcorr18Net,mul_sub]
  apply (abs_sub _ _).trans_lt
  exact (add_lt_add (hh n p j ho.1 ho.2.1 hj) (hi n p j hn ho hj)).trans_eq (add_halves ε)

end Selection
