import Run18RecoverTailChart
import Run18TailMassResult

/-! The exact inversion has the same limiting scale for arbitrarily
varying conditional laws, even in subexponential dimension. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {n : ℕ} {q : Fin n → ℝ} {a h x y w m : ℝ}

variable {ι : Type*} {F : Filter ι} {b f : ι → ℝ}

theorem recovertail18_vary {N : ι → ℕ} {Q : ∀ i, Fin (N i) → ℝ}
    (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hl : Tendsto (fun i => b i*log ((N i:ℝ)+1)) F (𝓝 0))
    (hq : ∀ᶠ i in F, Law (Q i)) :
    Tendsto (fun i => recovertail18X (1+b i) (f i) (Q i)/centerlaw18R (b i)) F (𝓝 m) := by
  have hn : Tendsto (fun i => b i*log (↑(N i+1 : ℕ))) F (𝓝 0) := by
    simpa only [Nat.cast_add,Nat.cast_one] using hl
  have ht := tailmass18_vary (N := fun i => N i+1)
    (P := fun i => recovertail18Chart (1+b i) (f i) (Q i))
    (J := fun _ => 0) hp hb hm hn
  have hv := ht (by
    filter_upwards [hq,centerlaw18_domain hp hb hm] with i hi hd
    exact recovertail18_valid hi hd.1 hd.2.1)
  apply hv.congr
  intro i
  change (1-recovertail18Chart (1+b i) (f i) (Q i) 0)/centerlaw18R (b i) = _
  rw [recovertail18Chart,recovertail18_zero,sub_sub_cancel]

theorem recovertail18_scale {Q : ι → Fin n → ℝ}
    (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hq : ∀ᶠ i in F, Law (Q i)) :
    Tendsto (fun i => recovertail18X (1+b i) (f i) (Q i)/centerlaw18R (b i)) F (𝓝 m) := by
  refine recovertail18_vary (N := fun _ => n) (Q := Q) hp hb hm ?_ hq
  simpa only [zero_mul] using (tendsto_nhdsWithin_iff.mp hb).1.mul_const (log ((n:ℝ)+1))

end Selection
