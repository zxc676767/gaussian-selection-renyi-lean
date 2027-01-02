import Run18TailWidthSum
import Run18TailCorrectResult

/-! Exact decomposition for any choice of the distinguished atom.
The critical parameter is used only in taking limits. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P : ∀ i, Fin (N i+1) → ℝ} {J : ∀ i, Fin (N i+1)}

variable {a ε : ℝ}

theorem tailwidth18_identity (hp : Law p) (j : Fin (n+1)) (u h : ℝ) :
    tailwidth18Z p u h = (∑ k, tailcost18U u (tailwidth18Y p j u k)) +
      tailcorr18Net p j u h := by
  rw [tailwidth18_sum hp,tailwidth18Z,tailcorr18Net,tailcorr18C,tailcharge18E]
  unfold tailwidth18Y
  ring

theorem tailwidth18_deviation (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (ha : a < 1/6) (q : ℕ) (he : 0 < ε) :
    ∀ᶠ i in F, ∀ (n : ℕ) (p : Fin (n+1) → ℝ) (j : Fin (n+1)),
      ((n+1:ℕ) : ℝ) ≤ exp (a*centerlaw18K (b i)) → Law p →
      entropy (1+b i) p = f i → (∀ k, p k ≤ p j) →
      |(centerlaw18K (b i))^q * (tailwidth18Z p (b i) (f i) -
        ∑ k, tailcost18U (b i) (tailwidth18Y p j (b i) k))| < ε := by
  filter_upwards [tailcorr18_net hp hb hm ha q he] with i hi
  intro n p j hn hu hv hj
  rw [tailwidth18_identity hu j,add_sub_cancel_left]
  exact hi n p j hn hu hv hj

end Selection
