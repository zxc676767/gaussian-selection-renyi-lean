import Run18WideMassFloor
import Run18WideMassPower
import Run18WideScalarResult

/-! Two limiting deficit bounds combined, using the stronger coefficient whenever the index is strictly below saturation. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {P : ∀ i, Fin (N i+1) → ℝ} {J : ∀ i, Fin (N i+1)}

theorem widemass18_result [F.NeBot] (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hn : ∀ᶠ i in F, 0 < N i)
    (hv : ∀ᶠ i in F, Law (P i) ∧ entropy (1+b i) (P i) = f i)
    (hs : Tendsto (fun i => (1-P i (J i))/centerlaw18R (b i)) F (𝓝 s))
    (hw : Tendsto (fun i => wideindex18W (N i) (centerlaw18K (b i))) F (𝓝 x)) :
    m*centerlaw18L ≤ s*widescalar18A x := by
  unfold widescalar18A
  split_ifs with hx
  · obtain ⟨h0,h1⟩ := tendsto_nhdsWithin_iff.mp hb
    have hh := widemass18_power hb hn hw hx
    have ht := (((h0.const_add 1).sub hh).mul hs).add (h0.mul hh)
    rw [add_zero,zero_mul,add_zero,mul_comm _ s] at ht
    exact le_of_tendsto_of_tendsto (centerlaw18_deficit hb hm) ht
      ((h1.and (hn.and hv)).mono fun i hi =>
        widemass18_bound hi.2.2.1 hi.1 hi.2.2.2 hi.2.1 (J i))
  rw [mul_one]
  exact widemass18_floor hb hm hv hs

end Selection
