import Run18TailTransferBase
import Run18TailTransferRecover

/-! Every cluster point of approximately optimal laws is optimal
for the limiting cost, even if the limit has zero coordinates. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P Q : ι → Fin (n+1) → ℝ} {J L : ι → Fin (n+1)}
variable {v w : Fin n → ℝ}
variable {e : ι → ℝ} {upper : Bool}

theorem tailpass18_opt [F.NeBot] (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, Law (P i) ∧ entropy (1+b i) (P i) = f i ∧
      ∀ k, P i k ≤ P i (J i))
    (he : Tendsto e F (𝓝 0))
    (ha : ∀ᶠ i in F, tailpass18Approx upper (b i) (f i) (e i) (P i))
    (hy : Tendsto (fun i => tailwidth18Y (P i) (J i) (b i)) F (𝓝 v)) :
    v ∈ shiftpair18Set n m ∧
      if upper then IsMaxOn shiftpair18Cost (shiftpair18Set n m) v
      else IsMinOn shiftpair18Cost (shiftpair18Set n m) v := by
  refine ⟨tailmass18_location hp hb hm hv hy,?_⟩
  have ht := tailwidth18_path hp hb hm hv hy
  cases upper
  · simp only [Bool.false_eq_true,if_false]
    intro w hw
    have hr := (tailpass18_lift hp hb hm hw).add he
    rw [add_zero] at hr
    apply le_of_mul_le_mul_left _ tailunif18_pos
    apply le_of_tendsto_of_tendsto ht hr
    filter_upwards [ha,recovertail18_exact hp hb hm hw] with i hi hh
    exact hi _ hh.1 hh.2.1
  simp only [if_true]
  intro w hw
  have hr := ht.add he
  rw [add_zero] at hr
  apply le_of_mul_le_mul_left _ tailunif18_pos
  apply le_of_tendsto_of_tendsto (tailpass18_lift hp hb hm hw) hr
  filter_upwards [ha,recovertail18_exact hp hb hm hw] with i hi hh
  exact hi _ hh.1 hh.2.1

end Selection
