import Run18TailChargePath

/-! Explicit bounds for the excess charge, and the fixed-alphabet
form of its asymptotic coefficient on the exact entropy fiber. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

theorem tailcharge18_finite (hp : Law p) (hu : 0 < u) (hv : u ≤ 1)
    (he : entropy (1+u) p = h) (hj : 0 < p j) :
    (1+u)/2*((1-p j)/centerlaw18R u)^2 ≤
      tailcharge18E p j u h / (u*centerlaw18R u) ∧
    tailcharge18E p j u h / (u*centerlaw18R u) ≤
      (1+u)/2*((1-p j)/centerlaw18R u)^2 / p j := by
  have ht : tailcharge18E p j u h / (u*centerlaw18R u) =
      tailcharge18A u (p j) / (u * (centerlaw18R u)^2) := by
    rw [tailcharge18_identity hp hu he,div_div,pow_two,mul_left_comm (centerlaw18R _) u]
  rw [ht]
  exact tailcharge18_scale hu hv hj (law_le_one hp j) (centerlaw18_radius _)

theorem tailcharge18_fixed {P : ι → Fin (n+1) → ℝ} {J : ι → Fin (n+1)}
    (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, Law (P i) ∧ entropy (1+b i) (P i) = f i ∧
      ∀ k, P i k ≤ P i (J i)) :
    Tendsto (fun i => tailcharge18E (P i) (J i) (b i) (f i) /
      (b i * centerlaw18R (b i))) F (𝓝 (m^2/2)) :=
  tailcharge18_path (N:=fun _ => n) (P:=P) (J:=J) hb (tailmass18_limit hp hb hm hv)
    (hv.mono fun _ hi => ⟨hi.1,hi.2.1⟩)

end Selection
