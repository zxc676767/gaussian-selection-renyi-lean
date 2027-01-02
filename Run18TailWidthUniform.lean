import Run18TailWidthIdentity
import Run18TailUniformResult

/-! A single threshold controls the error per coordinate for all
laws and dimensions up to an exponential cutoff. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P : ∀ i, Fin (N i+1) → ℝ} {J : ∀ i, Fin (N i+1)}

variable {a ε : ℝ}

theorem tailwidth18_uniform (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (ha : a < 1/6) (he : 0 < ε) :
    ∀ᶠ i in F, ∀ (n : ℕ) (p : Fin (n+1) → ℝ) (j : Fin (n+1)),
      ((n+1:ℕ) : ℝ) ≤ exp (a*centerlaw18K (b i)) → Law p →
      entropy (1+b i) p = f i → (∀ k, p k ≤ p j) →
      |tailwidth18Z p (b i) (f i) - tailtay18C * shiftpair18Cost
        (tailwidth18Y p j (b i))| < ε * (n+1 : ℝ) := by
  filter_upwards [tailcorr18_net hp hb hm ha 0 he,star18_window hp hb hm,
    tailunif18_size hb (m+1) he] with i hi hs ht
  intro n p j hn hu hv hj
  have hx := ht n _ (tailwidth18_box hu (hs _ p j hu hv hj))
  have hy := hi n p j hn hu hv hj
  rw [pow_zero,one_mul] at hy
  rw [tailwidth18_identity hu j,add_sub_right_comm,mul_add ε,mul_one]
  exact (abs_add_le _ _).trans_lt (add_lt_add_of_le_of_lt hx hy)

end Selection
