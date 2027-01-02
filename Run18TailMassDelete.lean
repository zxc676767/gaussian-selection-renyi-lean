import Run18TailMassLimit
import Run18ShiftPairVector

/-! Delete a designated leader, in the order on the remaining labels. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {p : Fin n → ℝ} {j : Fin n} {x u h r m : ℝ}

variable {ι : Type*} {F : Filter ι} {b f : ι → ℝ} {N : ι → ℕ}

def tailmass18Delete (p : Fin (n+1) → ℝ) (j : Fin (n+1)) (r : ℝ) (k : Fin n) :=
  p (j.succAbove k)/r

theorem tailmass18_delete {p : Fin (n+1) → ℝ} (hp : Law p)
    (j : Fin (n+1)) (hr : 0 < r) :
    tailmass18Delete p j r ∈ shiftpair18Set n ((1-p j)/r) := by
  refine ⟨fun k => div_nonneg (hp.1 _) hr.le,?_⟩
  have hs := hp.2
  rw [Fin.sum_univ_succAbove p j] at hs
  unfold tailmass18Delete
  rw [← Finset.sum_div,show (∑ k, p (j.succAbove k)) = 1-p j by linarith only [hs]]

theorem tailmass18_vector {P : ι → Fin (n+1) → ℝ} {J : ι → Fin (n+1)}
    (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, Law (P i) ∧ entropy (1+b i) (P i) = f i ∧
      ∀ k, P i k ≤ P i (J i)) :
    Tendsto (fun i => ∑ k, tailmass18Delete (P i) (J i) (centerlaw18R (b i)) k)
      F (𝓝 m) := by
  apply (tailmass18_limit hp hb hm hv).congr'
  filter_upwards [hv] with i hi
  exact (tailmass18_delete hi.1 (J i) (centerlaw18_radius _)).2.symm

end Selection
