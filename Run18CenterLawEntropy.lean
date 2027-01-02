import Run18CenterLawLog
import Run18HorizonLimit

/-! The entropy and its small power on a moving critical ray. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b f g : ι → ℝ} {m u h : ℝ}

theorem centerlaw18_entropy (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) :
    Tendsto f F (𝓝[>] 0) :=
  horizon18_input centerlaw18_z hb (centerlaw18_h_pos hp hb hm) (centerlaw18_log hp hb hm)

theorem centerlaw18_power_h (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) :
    Tendsto (fun i => f i ^ b i) F (𝓝 (exp (-horizon18Z))) := by
  apply ((Real.continuous_exp.tendsto (-horizon18Z)).comp (centerlaw18_log hp hb hm).neg).congr'
  filter_upwards [centerlaw18_h_pos hp hb hm] with i hi
  change exp (-(b i*log (1/f i))) = _
  rw [one_div,log_inv,mul_neg,neg_neg,Real.rpow_def_of_pos hi,mul_comm]

theorem centerlaw18_domain (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m)) :
    ∀ᶠ i in F, 1 < 1+b i ∧ f i ∈ Ioo 0 (log 2) ∧ 1+b i-1 ≤ 1/37 :=
  horizon18_domain hb (centerlaw18_entropy hp hb hm)

end Selection
