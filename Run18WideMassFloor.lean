import Run18WideMassBound
import Run18TinyWidthFloor

/-! A positive limiting mass always forces a positive normalized tail, including the saturated case. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {P : ∀ i, Fin (N i+1) → ℝ} {J : ∀ i, Fin (N i+1)}

theorem widemass18_floor [F.NeBot] (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, Law (P i) ∧ entropy (1+b i) (P i) = f i)
    (hs : Tendsto (fun i => (1-P i (J i))/centerlaw18R (b i)) F (𝓝 s)) :
    m*centerlaw18L ≤ s := by
  obtain ⟨h0,h1⟩ := tendsto_nhdsWithin_iff.mp hb
  have ht := (h0.const_add 1).mul hs
  rw [add_zero,one_mul] at ht
  apply le_of_tendsto_of_tendsto (centerlaw18_deficit hb hm) ht
  filter_upwards [h1,hv] with i hu hi
  change (1-exp (-(b i*f i)))/centerlaw18R (b i) ≤ (1+b i)*((1-P i (J i))/centerlaw18R (b i))
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right (tinywidth18_deficit hi.1 hu hi.2 _) (centerlaw18_radius _).le

end Selection
