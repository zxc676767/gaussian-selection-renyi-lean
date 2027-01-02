import Run18RecoverTailScale

/-! Recover an arbitrary nonnegative target, allowing zero entries. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {q : Fin n → ℝ} {a h x y w m : ℝ}

variable {ι : Type*} {F : Filter ι} {b f : ι → ℝ}

def recovertail18Lift (a h m : ℝ) (y : Fin n → ℝ) :=
  recovertail18Chart a h (fun k => y k/m)

theorem recovertail18_normalize (hp : 0 < m) {y : Fin n → ℝ} (hy : y ∈ shiftpair18Set n m) :
    Law (fun k => y k/m) := by
  refine ⟨fun k => div_nonneg (hy.1 k) hp.le,?_⟩
  rw [← Finset.sum_div,hy.2,div_self hp.ne']

theorem recovertail18_exact (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    {y : Fin n → ℝ} (hy : y ∈ shiftpair18Set n m) :
    ∀ᶠ i in F, Law (recovertail18Lift (1+b i) (f i) m y) ∧
      entropy (1+b i) (recovertail18Lift (1+b i) (f i) m y) = f i ∧
      ∀ k, recovertail18Lift (1+b i) (f i) m y k ≤ recovertail18Lift (1+b i) (f i) m y 0 := by
  filter_upwards [centerlaw18_domain hp hb hm] with i hi
  exact recovertail18_valid (recovertail18_normalize hp hy) hi.1 hi.2.1

theorem recovertail18_limit (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    {y : Fin n → ℝ} (hy : y ∈ shiftpair18Set n m) :
    Tendsto (fun i => tailmass18Delete (recovertail18Lift (1+b i) (f i) m y) 0
      (centerlaw18R (b i))) F (𝓝 y) := by
  have ht := recovertail18_scale (Q := fun _ k => y k/m) hp hb hm
    (Eventually.of_forall fun _ => recovertail18_normalize hp hy)
  apply tendsto_pi_nhds.mpr
  intro k
  have hk := ht.mul_const (y k/m)
  rw [mul_div_cancel₀ _ hp.ne'] at hk
  apply hk.congr
  intro i
  change recovertail18X (1+b i) (f i) (fun k => y k/m)/centerlaw18R (b i)*(y k/m) =
    tailmass18Delete (recovertail18Lift (1+b i) (f i) m y) 0 (centerlaw18R (b i)) k
  rw [tailmass18Delete,Fin.succAbove_zero_apply,recovertail18Lift,recovertail18Chart,
    recovertail18_succ,div_mul_eq_mul_div]

end Selection
