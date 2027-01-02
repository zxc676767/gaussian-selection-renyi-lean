import Run18RateMassBounds
import Run18RateMassLimits

/-! At fixed finite dimension the true scaled mass of all followers differs from the entropy coordinate by a term negligible at the displacement scale. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace Selection

variable {ι : Type*} {F : Filter ι} {b : ι → ℝ} {u h x t y m s : ℝ}

variable {n : ℕ} {p : Fin (n+1) → ℝ} {j : Fin (n+1)}

variable {r g f : ι → ℝ} {N : ι → ℕ}

variable {a ε : ℝ} {l : ℕ}

variable {P Q : ι → Fin (n+1) → ℝ} {J L : ι → Fin (n+1)}
variable {v w : Fin n → ℝ}

theorem ratemass18_result (hp : 0 < m) (hb : Tendsto b F (𝓝[>] 0))
    (hm : Tendsto (fun i => centerlaw18M (b i) (f i)) F (𝓝 m))
    (hv : ∀ᶠ i in F, Law (P i) ∧ entropy (1+b i) (P i) = f i ∧
      ∀ k, P i k ≤ P i (J i)) :
    Tendsto (fun i => (ratemass18S (P i) (J i) (b i) - centerlaw18M (b i) (f i)) /
      ratescale18R (b i)) F (𝓝 0) := by
  let S i := ratemass18S (P i) (J i) (b i)
  have hs : Tendsto S F (𝓝 m) := tailmass18_limit hp hb hm hv
  have ht : Tendsto (fun i => centerlaw18D (b i)*(S i-centerlaw18M (b i) (f i)) /
      ratescale18R (b i)) F (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (ratemass18_lower hb n)
      (ratemass18_upper hb hp hs) ?_ ?_
    · filter_upwards [hv,(tendsto_nhdsWithin_iff.mp hb).2,centerlaw18_d_pos hb,
        ratescale18_pos hb] with i hi hu hd hr
      exact div_le_div_of_nonneg_right (ratemass18_bounds hi.1 hu hi.2.1 (J i) hd).1 hr.le
    filter_upwards [hv,(tendsto_nhdsWithin_iff.mp hb).2,centerlaw18_d_pos hb,
      ratescale18_pos hb] with i hi hu hd hr
    exact div_le_div_of_nonneg_right (ratemass18_bounds hi.1 hu hi.2.1 (J i) hd).2 hr.le
  have h := ht.div (centerlaw18_d hb) centerlaw18_pos.ne'
  rw [zero_div] at h
  apply h.congr'
  filter_upwards [centerlaw18_d_pos hb] with i hi
  simp only [Pi.div_apply,S]
  rw [div_right_comm,mul_div_cancel_left₀ _ hi.ne']

end Selection
