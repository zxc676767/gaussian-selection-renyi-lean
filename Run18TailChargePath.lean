import Run18TailChargeLimit
import Run18TailChargeIdentity

/-! If the deleted mass is on the critical scale, its limit
determines the first correction on any moving finite alphabet. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {P : ∀ i, Fin (N i+1) → ℝ} {J : ∀ i, Fin (N i+1)}

theorem tailcharge18_path (hb : Tendsto b F (𝓝[>] 0))
    (hg : Tendsto (fun i => (1-P i (J i))/centerlaw18R (b i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, Law (P i) ∧ entropy (1+b i) (P i) = f i) :
    Tendsto (fun i => tailcharge18E (P i) (J i) (b i) (f i) /
      (b i * centerlaw18R (b i))) F (𝓝 (m^2/2)) := by
  have ht := tailcharge18_limit (g:=fun i => P i (J i)) hb (centerlaw18_zero hb)
    (Eventually.of_forall fun _ => centerlaw18_radius _) hg
    (hv.mono fun i hi => law_le_one hi.1 (J i))
  apply ht.congr'
  filter_upwards [hv,(tendsto_nhdsWithin_iff.mp hb).2] with i hi hu
  rw [tailcharge18_identity hi.1 hu hi.2,div_div,pow_two,mul_left_comm (centerlaw18R _) (b i)]

theorem tailcharge18_vary (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hl : Tendsto (fun i => b i*log ((N i+1:ℕ) : ℝ)) F (𝓝 0))
    (hv : ∀ᶠ i in F, Law (P i) ∧ entropy (1+b i) (P i) = f i ∧
      ∀ k, P i k ≤ P i (J i)) :
    Tendsto (fun i => tailcharge18E (P i) (J i) (b i) (f i) /
      (b i * centerlaw18R (b i))) F (𝓝 (m^2/2)) :=
  tailcharge18_path hb (tailmass18_vary hp hb hm hl hv)
    (hv.mono fun _ hi => ⟨hi.1,hi.2.1⟩)

end Selection
