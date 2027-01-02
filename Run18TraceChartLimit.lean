import Run18TraceChartBase
import Run18TailMassLimit
import Run18CenterLawEntropy

/-! The recovered mass per follower tends to the total limiting mass divided by the number of followers. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

theorem trchart18_limit (n : ℕ) [NeZero n] (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) :
    Tendsto (fun i => trchart18Y n (b i) (f i)) F (𝓝 (m/(n:ℝ))) := by
  have he := (centerlaw18_domain hp hb hm).mono fun _ h =>
    recovertail18_valid (trchart18_law n) h.1 h.2.1
  have ht := tailmass18_limit
    (P:=fun i => recovertail18Chart (1+b i) (f i) (trchart18Q n))
    (J:=fun _ => 0) hp hb hm he
  simpa only [recovertail18Chart,recovertail18_zero,sub_sub_cancel]
    using ht.div_const (n:ℝ)

end Selection
